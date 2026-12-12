#!/usr/bin/env python3
"""Draw reproducible, unlabelled paragraph samples from pinned local source text."""

import argparse
from bisect import bisect_right
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

from dated_references import day_key
from norm_sources import CorpusIndex, Position, Rejection, ROOT


PLAN_SCHEMA = "cnlaw.norm.blind-plan.v1"
SCHEMA = "cnlaw.norm.blind-sample.v1"
ALGORITHM = "sha256-ranked-paragraphs-v1"
EVIDENCE_FILES = ("corpus/manifest.json", "corpus/edition_events.json")


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise Rejection("duplicate_key", key)
        result[key] = value
    return result


def exact_fields(obj, names, field):
    if not isinstance(obj, dict):
        raise Rejection("expected_object", field)
    for key in names:
        if key not in obj:
            raise Rejection("missing_field", f"{field}.{key}")
    extra = sorted(obj.keys() - set(names))
    if extra:
        raise Rejection("unknown_field", f"{field}.{extra[0]}")


def validate_plan(plan):
    """Normalize order without accepting duplicate strata or implicit snapshot pins."""
    exact_fields(plan, ("schema", "as_of", "seed", "strata"), "plan")
    if plan["schema"] != PLAN_SCHEMA:
        raise Rejection("unsupported_schema", "plan.schema")
    try:
        day_key(plan["as_of"])
    except (TypeError, ValueError):
        raise Rejection("invalid_date", "plan.as_of") from None
    if type(plan["seed"]) is not int or plan["seed"] < 0:
        raise Rejection("invalid_seed", "plan.seed")
    if not isinstance(plan["strata"], list) or not plan["strata"]:
        raise Rejection("expected_nonempty_list", "plan.strata")
    seen = set()
    for n, stratum in enumerate(plan["strata"]):
        field = f"plan.strata[{n}]"
        exact_fields(stratum, ("corpus", "sha256", "quota"), field)
        law = stratum["corpus"]
        if not isinstance(law, str) or re.fullmatch(r"[a-zA-Z0-9_-]+", law) is None:
            raise Rejection("invalid_corpus_id", field + ".corpus")
        if law in seen:
            raise Rejection("duplicate_stratum", field + ".corpus")
        seen.add(law)
        pin = stratum["sha256"]
        if not isinstance(pin, str) or re.fullmatch(r"[0-9a-f]{64}", pin) is None:
            raise Rejection("invalid_sha256", field + ".sha256")
        if type(stratum["quota"]) is not int or stratum["quota"] < 0:
            raise Rejection("invalid_quota", field + ".quota")
    return {**plan, "strata": sorted(plan["strata"], key=lambda s: s["corpus"])}


def source(p):
    return dict(corpus=p.corpus, sha256=p.digest, article=p.article,
                suffix=p.suffix, path=list(p.path))


def position_key(p):
    return p.corpus, p.digest, p.article, p.suffix, p.path


def iso_day(day):
    text = f"{day:08d}"
    return f"{text[:4]}-{text[4:6]}-{text[6:]}"


def window_evidence(index, p):
    """Expose the same nearest recorded window selected by CorpusIndex.evidence."""
    key = (p.corpus, 0, 0, 0, ())
    for length in range(len(p.path), -1, -1):
        candidate = (p.corpus, 1, p.article, p.suffix, p.path[:length])
        if candidate in index.windows:
            key = candidate
            break
    window = index.windows.get(key)
    if window is None:
        return None
    start, ending = window
    return dict(basis="provision" if key[1] else "edition",
                scope=dict(article=key[2], suffix=key[3], path=list(key[4])),
                effective_from=iso_day(start),
                effective_until=iso_day(ending[0]) if ending else None,
                end_reason=ending[1] if ending else None)


def eligibility(index, p, day):
    """A complete paragraph is excluded if any indexed descendant is inactive."""
    evidence = window_evidence(index, p)
    try:
        index.evidence(p, day, "source")
    except Rejection as exc:
        return None, dict(source=source(p), reason=exc.code, validity=evidence)
    key = (p.corpus, p.article, p.suffix)
    paths = {path for path in index.excerpts(key)
             if len(path) > len(p.path) and path[:len(p.path)] == p.path}
    # Include registered descendants even if the source index cannot locate them.
    paths.update(path for (law, rank, art, suffix, path) in index.windows
                 if rank == 1 and (law, art, suffix) == key
                 and len(path) > len(p.path) and path[:len(p.path)] == p.path)
    failures, overrides = [], []
    for path in sorted(paths):
        child = Position(p.corpus, p.digest, p.article, p.suffix, path)
        child_window = window_evidence(index, child)
        try:
            index.evidence(child, day, "descendant")
        except Rejection as exc:
            failures.append(dict(source=source(child), reason=exc.code, validity=child_window))
        if (p.corpus, 1, p.article, p.suffix, path) in index.windows:
            overrides.append(dict(path=list(path), window=child_window))
    if failures:
        return None, dict(source=source(p), reason="unavailable_descendant",
                          validity=evidence, descendants=failures)
    return {**evidence, "checked_descendants": [list(path) for path in sorted(paths)],
            "descendant_overrides": overrides}, None


def source_record(index, p, evidence):
    article = index.articles[(p.corpus, p.article, p.suffix)]
    raw = index.raw[article.source_file]
    _, offsets = index.line_data[article.source_file]
    spans = index.locate(p, "source")
    segments = []
    for start, stop in spans:
        segments.append(dict(start_char=start, end_char=stop,
                             start_line=bisect_right(offsets, start),
                             end_line=bisect_right(offsets, stop - 1),
                             text=raw[start:stop]))
    return dict(source=source(p), source_file=article.source_file,
                source_file_sha256=digest(raw.encode("utf-8")),
                article_heading=article.header_raw, segments=segments, validity=evidence,
                annotation=dict(status="unlabelled", annotator=None, norms=None, notes=None))


def selection_digest(seed, p):
    return digest(canonical(dict(algorithm=ALGORITHM, seed=seed, source=source(p))).encode("utf-8"))


def sample(plan, index):
    """Sample each corpus edition independently, without model or Norm inputs."""
    plan = validate_plan(plan)
    for stratum in plan["strata"]:
        law = stratum["corpus"]
        if law not in index.meta:
            raise Rejection("unknown_corpus", law)
        if stratum["sha256"] != index.meta[law]["sha256"]:
            raise Rejection("wrong_snapshot", law)
    day = day_key(plan["as_of"])
    strata, samples = [], []
    for stratum in plan["strata"]:
        law = stratum["corpus"]
        positions, eligible, excluded = set(), [], []
        for key in sorted(k for k in index.articles if k[0] == law):
            for paragraph in sorted(index.articles[key].paragraphs, key=lambda p: p.para_no):
                p = Position(law, stratum["sha256"], key[1], key[2], (paragraph.para_no,))
                if p in positions:
                    raise Rejection("duplicate_position", law)
                positions.add(p)
                evidence, rejection = eligibility(index, p, day)
                if rejection is None:
                    eligible.append((p, evidence))
                else:
                    excluded.append(rejection)
        eligible.sort(key=lambda pair: position_key(pair[0]))
        ranked = sorted(eligible, key=lambda pair: (selection_digest(plan["seed"], pair[0]),
                                                   position_key(pair[0])))
        chosen = sorted(ranked[:stratum["quota"]], key=lambda pair: position_key(pair[0]))
        for p, evidence in chosen:
            samples.append(source_record(index, p, evidence))
        counts = dict(population=len(positions), eligible=len(eligible), excluded=len(excluded),
                      requested=stratum["quota"], selected=len(chosen),
                      shortfall=max(0, stratum["quota"] - len(chosen)))
        strata.append(dict(corpus=law, edition=index.meta[law], counts=counts,
                           eligible_frame_sha256=digest(canonical([source(p) for p, _ in eligible]).encode("utf-8")),
                           exclusions_by_reason=dict(sorted(Counter(e["reason"] for e in excluded).items())),
                           exclusions=excluded))
    totals = {key: sum(s["counts"][key] for s in strata)
              for key in ("population", "eligible", "excluded", "requested", "selected", "shortfall")}
    return dict(schema=SCHEMA, algorithm=ALGORITHM, plan=plan, unit="source_paragraph",
                status="quota_shortfall" if totals["shortfall"] else "complete",
                counts=totals, strata=strata, samples=samples,
                annotation_status="unlabelled", gold_norm_count=None,
                scope_note="Only parsed paragraphs of the explicitly pinned corpus editions are in scope. "
                           "Recorded validity is checked as of the plan date; it is not a case-specific legal opinion. "
                           "Sampled paragraph counts are not human-annotated Norm counts.")


def run(plan, root=ROOT):
    plan = validate_plan(plan)
    before = {name: (root / name).read_bytes() for name in EVIDENCE_FILES}
    events = json.loads(before["corpus/edition_events.json"], object_pairs_hook=unique_object)
    if not isinstance(events, list) or any(not isinstance(event, dict) for event in events):
        raise Rejection("source_verification_failed", "corpus/edition_events.json")
    index = CorpusIndex(root)
    result = sample(plan, index)
    if any((root / name).read_bytes() != data for name, data in before.items()):
        raise Rejection("evidence_changed_during_run", "corpus")
    result["input_files"] = {name: digest(data) for name, data in before.items()}
    laws = {s["corpus"] for s in plan["strata"]}
    result["edition_events"] = sorted(
        [event for event in events
         if laws.intersection(event.get("old_editions", []) + event.get("new_editions", []))],
        key=canonical,
    )
    return result


def main(argv=None):
    # Redirected streams may otherwise use GBK/ASCII (or CRLF on Windows).
    # Keep both the source text and diagnostics reproducible UTF-8 JSON.
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", newline="\n")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path, help="explicit date, seed, corpus SHA-256 pins and quotas (JSON)")
    parser.add_argument("--root", type=Path, default=ROOT, help="local corpus repository root")
    args = parser.parse_args(argv)
    try:
        try:
            plan = json.loads(args.plan.read_bytes(), object_pairs_hook=unique_object)
        except (UnicodeError, ValueError) as exc:
            if isinstance(exc, Rejection):
                raise
            raise Rejection("invalid_json", "plan") from exc
        result = run(plan, args.root)
        output = json.dumps(result, ensure_ascii=False, sort_keys=True, indent=2)
        # Reject malformed escaped metadata before writing any sample bytes.
        output.encode("utf-8")
    except Rejection as exc:
        # Invalid JSON strings can contain lone surrogate escapes. Diagnostics
        # must stay encodable even when they quote such an offending field.
        print(json.dumps(dict(schema=SCHEMA, status="error", code=exc.code, field=exc.field),
                         ensure_ascii=True, sort_keys=True), file=sys.stderr)
        return 2
    except (OSError, ValueError, TypeError, KeyError) as exc:
        print(json.dumps(dict(schema=SCHEMA, status="error", code="source_verification_failed",
                              detail=str(exc)), ensure_ascii=True, sort_keys=True), file=sys.stderr)
        return 2
    print(output)
    return 1 if result["counts"]["shortfall"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
