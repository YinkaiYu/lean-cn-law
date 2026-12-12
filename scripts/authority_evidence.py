"""Compare registered parents with indexed national-law citations, without deciding authorization."""
import argparse
from bisect import bisect_right
from collections import defaultdict
import json
import re
import sys

from build_skeleton import statute_repealed_locations
from citation_evidence_gaps import DEEP_AFTER_MENTION, DEEP_IN_MENTION, describe_position
from citation_index import INSTRUMENT_IDS, reference_order
from dated_references import day_key
from norm_sources import CorpusIndex
from parsers import CLAUSE_GROUP_RE, article_parts, extract_refs_for_corpus


VERSION_PREFIX = re.compile(
    r"(?:原|旧版?|(?:修正|修订|修改|废止)前|\d{4}年(?:修正|修订|修改)?版?)\s*的?\s*$"
)


def snapshot(meta):
    edition = meta["id"]
    instrument = meta.get("historical_edition_of", edition)
    return {
        "edition": edition, "law_id": INSTRUMENT_IDS.get(instrument, instrument),
        "title_zh": meta["title_zh"], "sha256": meta["sha256"],
        "effective_date": meta["effective_date"], "document_number": meta.get("document_number"),
        "norm_level": meta["norm_level"], "local_file": meta["local_file"],
    }


def registration(index, parent):
    if not parent:
        return "missing", None
    if parent not in index.meta:
        return "unknown", None
    record = snapshot(index.meta[parent])
    if parent not in index.current_statutes:
        return "historical", record
    if record["norm_level"] != "nationalLaw":
        return "outside_scope", record
    return "registered", record


def relation(row, target):
    if row["registration"] != "registered":
        return "no_comparable_parent"
    parent = row["parent"]
    if target["edition"] == parent["edition"]:
        return "registered_edition"
    if target["law_id"] == parent["law_id"]:
        return "same_law_other_corpus"
    return "other_law"


def edition_gap(index, family, source, target, words):
    # Compare versions of this specific corpus, not distinct books of the same law.
    start = day_key(index.meta[source]["effective_date"])
    match = CLAUSE_GROUP_RE.fullmatch(words)
    number = match["document_number"] if match else None
    candidates = []
    for edition in family:
        meta = index.meta[edition]
        if number and number != meta.get("document_number"):
            continue
        _, ending = index.windows.get((edition, 0, 0, 0, ()), (None, None))
        if day_key(meta["effective_date"]) <= start and (ending is None or start < ending[0]):
            candidates.append(edition)
    if candidates != [target]:
        return {"reason": "target_edition_unconfirmed", "candidate_editions": sorted(candidates)}
    return None


def mention(raw, spans, words):
    # A shorter chain can be a prefix of a different mention in the same paragraph.
    for start, stop in spans:
        for match in CLAUSE_GROUP_RE.finditer(raw, start, stop):
            if match[0] != words:
                continue
            if DEEP_IN_MENTION.search(words) or DEEP_AFTER_MENTION.match(raw, match.end(), stop):
                continue
            if VERSION_PREFIX.search(raw[start:match.start()]):
                continue
            return match.start()
    return None


def evidence(index, ref, family, repealed):
    source, target = ref.source_law_id, ref.target_law_id
    key = (source, *article_parts(ref.source_article))
    origin = describe_position(index, (*key, (ref.source_para,)))
    path = () if ref.target_para is None else (ref.target_para,)
    destination = describe_position(index, (target, *article_parts(ref.target_article), path))
    destination.update(snapshot(index.meta[target]))
    item = {"source": origin, "words": ref.words, "target": destination}
    if ref.is_external or not ref.resolved or destination["line"] is None:
        return {**item, "reason": "unresolved_target"}
    if ((ref.source_article, ref.source_para) in repealed[source]
            or (ref.target_article, ref.target_para) in repealed[target]):
        return {**item, "reason": "historical_provision"}
    spans = index.excerpts(key)[(ref.source_para,)]
    offset = mention(index.raw[origin["file"]], spans, ref.words)
    if offset is None:
        return {**item, "reason": "unconfirmed_mention"}
    item["citation_line"] = bisect_right(index.line_data[origin["file"]][1], offset)
    gap = edition_gap(index, family, source, target, ref.words)
    if gap:
        item.update(gap)
    return item


def report(index):
    rows = {}
    families = defaultdict(list)
    for edition, meta in index.meta.items():
        families[meta.get("historical_edition_of", edition)].append(edition)
    for source in sorted(index.current_statutes):
        meta = index.meta[source]
        if meta["norm_level"] != "judicialInterpretation":
            continue
        parent = meta.get("parent_law_id")
        status, record = registration(index, parent)
        rows[source] = {
            "source": snapshot(meta), "parent_law_id": parent, "registration": status, "parent": record,
            "citations": [], "excluded": [], "review": "pending",
            "unverified": ["authority_basis", "issuer_and_matter", "procedure_and_document_number",
                           "publication_and_filing", "scope", "text_and_facts"],
            "review_reasons": [] if status == "registered" else [f"parent_{status}"],
        }

    repealed = {
        key: statute_repealed_locations(index.meta[key], list(articles.values()))
        for key, articles in index.current_statutes.items()
    }
    # Retain different wording at the same endpoints (e.g. an item and a whole paragraph).
    refs = extract_refs_for_corpus(index.current_statutes, preserve_mentions=True)
    seen = set()
    for ref in sorted(refs, key=reference_order):
        row = rows.get(ref.source_law_id)
        target = ref.target_law_id
        if row is None or target not in index.current_statutes or index.meta[target]["norm_level"] != "nationalLaw":
            continue
        key = (reference_order(ref), ref.words)
        if key in seen:
            continue
        seen.add(key)
        item = evidence(index, ref, families[target], repealed)
        if "reason" in item:
            row["excluded"].append(item)
        else:
            item["relation"] = relation(row, item["target"])
            row["citations"].append(item)

    for row in rows.values():
        reasons = row["review_reasons"]
        relations = {item["relation"] for item in row["citations"]}
        if not relations:
            reasons.append("no_located_national_law_citation")
        if row["registration"] == "registered" and "registered_edition" not in relations:
            reasons.append("no_registered_edition_citation")
        reasons.extend(sorted(relations & {"other_law", "same_law_other_corpus"}))
        reasons.extend(sorted({item["reason"] for item in row["excluded"]}))
    return {"schema_version": 1, "interpretations": list(rows.values())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    try:
        result = report(CorpusIndex())
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"Could not inspect corpus evidence: {exc}\n")
    sys.stdout.buffer.write((json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
