"""Generate dated-window fixtures from corpus metadata, edition events, and partial-repeal records."""
from datetime import date
import json

from parsers import CHAIN_TOKEN_RE, CLAUSE_GROUP_RE, article_parts, child_paths


END_REASON_BY_EVENT = {
    "amendment": "superseded",
    "repeal": "repealed",
    "expiry": "expired",
}
VALID_END_REASONS = set(END_REASON_BY_EVENT.values())


def day_key(value):
    parsed = date.fromisoformat(value)
    if parsed.isoformat() != value:
        raise ValueError(f"Expected canonical date, got {value!r}")
    return int(value.replace("-", ""))


def _format_ending(ending):
    if ending is None:
        return "none"
    stop, reason = ending
    return f"some ({stop}, .{reason})"


def repeal_path(row):
    """Return the full structural path, defaulting legacy records to the whole paragraph."""
    raw_path = row.get("path", (row["paragraph"],))
    if not isinstance(raw_path, (list, tuple)):
        raise ValueError(f"Invalid structural path {raw_path!r} for {row}")
    return tuple(raw_path)


def _repeal_location(row):
    """Check all location fields before using them as keys or comparing positions."""
    for field in ("article", "authority_article"):
        base, suffix = article_parts(row.get(field))
        if type(base) is not int or base <= 0 or type(suffix) is not int or suffix < 0:
            raise ValueError(f"Invalid or missing {field}: {row.get(field)!r}")
    paragraph = row.get("paragraph")
    if type(paragraph) is not int or paragraph <= 0:
        raise ValueError(f"Invalid or missing paragraph: {paragraph!r}")
    authority = row.get("authority_id")
    if not isinstance(authority, str) or not authority.strip():
        raise ValueError(f"Invalid or missing authority_id: {authority!r}")
    path = repeal_path(row)
    if any(type(step) is not int or step <= 0 for step in path):
        raise ValueError(f"Invalid structural path {path!r} for {row}")
    if path and path[0] != paragraph:
        raise ValueError(f"Structural path {path!r} disagrees with paragraph {paragraph} for {row}")
    return path


def _validate_deep_path(path, article_obj):
    if len(path) < 2:
        return
    if hasattr(article_obj, "child_paths"):
        children = article_obj.child_paths
    elif all(hasattr(para, "items") for para in article_obj.paragraphs):
        children = child_paths(article_obj)
    else:
        children = ()
    if not any(tuple(child) == path for child in children):
        raise ValueError(f"Unknown deep structural path {path!r}")


def _check_repeal(row, statutes, corpus_id):
    if not isinstance(row, dict):
        raise ValueError("Expected a repeal record")
    path = _repeal_location(row)
    section = statutes.get(corpus_id, {}).get(row["article"])
    if section is None:
        raise ValueError(f"Missing target article {row['article']}")
    if not any(p.para_no == row["paragraph"] for p in section.paragraphs):
        raise ValueError(f"Missing target paragraph {row['paragraph']} in article {row['article']}")
    _validate_deep_path(path, section)
    authority = row["authority_id"]
    if authority not in statutes:
        raise ValueError(f"Unknown authority_id {authority!r}")
    if row["authority_article"] not in statutes[authority]:
        raise ValueError(f"Missing authority_article {row['authority_article']} in {authority}")
    return path


def collect_repeal_rows(editions, statutes, current_ids):
    """Collect all scope records while keeping legacy citation flags paragraph-specific."""
    rows = []
    legacy_locations = set()
    for edition in editions:
        corpus_id = edition["id"]
        for index, row in enumerate(edition.get("repealed_paragraphs", [])):
            try:
                path = _check_repeal(row, statutes, corpus_id)
            except ValueError as exc:
                raise ValueError(f"{corpus_id} repealed_paragraphs[{index}]: {exc}") from exc
            article, paragraph = row["article"], row["paragraph"]
            if corpus_id in current_ids and path == (paragraph,):
                legacy_locations.add((corpus_id, article, paragraph))
            rows.append({**row, "law_id": corpus_id})
    return rows, legacy_locations


def repeal_authority_evidence(ref, row, statutes, authority_digests):
    """Locate a registered, unambiguous paragraph-to-paragraph repeal sentence."""
    if row is None or row.get("end_reason", "repealed") != "repealed":
        return None
    if tuple(row.get("path", (row["paragraph"],))) != (row["paragraph"],):
        return None

    evidence = row.get("authority_evidence")
    if not isinstance(evidence, dict):
        return None
    # The reviewed file binds the statement to its full context, including earlier paragraphs.
    digest = authority_digests.get(ref.source_law_id)
    if digest is None or digest != evidence.get("source_sha256"):
        return None
    paragraph = evidence.get("paragraph")
    if type(paragraph) is not int or paragraph <= 0:
        return None
    if (ref.source_law_id, ref.source_article, ref.source_para) != (
        row["authority_id"], row["authority_article"], paragraph,
    ) or ref.occurrence_count != 1:
        return None

    # The supported sentence has one direct paragraph citation as its entire subject.
    citation = CLAUSE_GROUP_RE.fullmatch(ref.words)
    token = CHAIN_TOKEN_RE.fullmatch(citation["chain"]) if citation else None
    if not token or not token["start"] or not token["para"] or token["end"]:
        return None
    sentence = evidence.get("sentence")
    if sentence != f"{ref.words}同时废止。":
        return None

    article = statutes[ref.source_law_id][ref.source_article]
    source = next(p for p in article.paragraphs if p.para_no == paragraph)
    first_line = source.text.partition("\n")[0]
    # Require the complete sentence on the paragraph's source line.
    if sentence not in first_line:
        return None
    return {
        "source_file": article.source_file,
        "line": source.line_no,
        "sentence": sentence,
        "effective_date": row["effective_date"],
    }


def collect_dated_reference_data(
    corpora,
    statutes,
    repeal_rows,
    historical_refs,
    *,
    historical_editions=None,
    edition_events=None,
):
    by_id = {c["id"]: c for c in corpora}
    if len(by_id) != len(corpora):
        raise ValueError("Duplicate corpus id")
    all_editions = list(corpora) + list(historical_editions or [])
    all_by_id = {c["id"]: c for c in all_editions}
    if len(all_by_id) != len(all_editions):
        raise ValueError("Duplicate corpus or historical edition id")

    endpoints = {}
    events = []
    provision_windows = {}

    def norm(law, art, para):
        base, suffix = (art.base, art.suffix) if hasattr(art, "base") else (art, 0)
        return (law, base, suffix, para)

    def put(t, start, end=None):
        row = (start, end)
        if t in endpoints and endpoints[t] != row:
            raise ValueError(f"Inconsistent recorded windows at {t}")
        endpoints[t] = row

    def put_provision(scope_key, start, ending=None):
        row = (start, ending)
        if scope_key in provision_windows and provision_windows[scope_key] != row:
            raise ValueError(f"Inconsistent provision validity window at {scope_key}")
        provision_windows[scope_key] = row

    corpus_endings = {}
    linked_editions = set(by_id)
    for ev in edition_events or []:
        linked_editions.update(ev.get("old_editions", []))
        linked_editions.update(ev.get("new_editions", []))
        kind = ev["kind"]
        eff = day_key(ev["effective"])
        for old_id in ev.get("old_editions", []):
            if kind not in END_REASON_BY_EVENT:
                raise ValueError(f"Event kind {kind!r} cannot end edition {old_id!r}")
            if old_id not in all_by_id:
                raise ValueError(f"Unknown edition {old_id!r} in event {ev.get('event_id')!r}")
            start = day_key(all_by_id[old_id]["effective_date"])
            if not start < eff:
                raise ValueError(f"Invalid edition timeline for {old_id!r}: {start} >= {eff}")
            end_pair = (eff, END_REASON_BY_EVENT[kind])
            if old_id in corpus_endings and corpus_endings[old_id] != end_pair:
                raise ValueError(f"Conflicting end dates for edition {old_id!r}")
            corpus_endings[old_id] = end_pair

    for edition in all_editions:
        cid = edition["id"]
        if cid not in linked_editions:
            continue
        start = day_key(edition["effective_date"])
        put_provision((cid, 0, 0, 0, ()), start, corpus_endings.get(cid))

    # Validate repeal rows keyed by full structural path so sibling deep-path repeals
    # in the same paragraph do not collide, while legacy paragraph windows only record
    # exact paragraph-level (`path == (p,)`) cutoffs.
    provision_cutoffs = {}
    legacy_cutoffs = {}
    prepared_rows = []
    for row in repeal_rows:
        law = row["law_id"]
        if law not in all_by_id:
            raise ValueError(f"Unknown edition {law!r} for {row}")
        try:
            path = _check_repeal(row, statutes, law)
        except ValueError as exc:
            raise ValueError(f"{law}: {exc}") from exc
        p = row["paragraph"]
        target_key = norm(law, row["article"], p)
        base, suffix = target_key[1], target_key[2]
        prov_key = (law, base, suffix, path)
        if prov_key in provision_cutoffs:
            raise ValueError(f"Duplicate repeal endpoint {prov_key}")
        change = day_key(row["effective_date"])
        provision_cutoffs[prov_key] = change
        if path == (p,):
            legacy_cutoffs[target_key] = change
        prepared_rows.append((row, target_key, path, change))

    # Reject nested provision repeals where a narrower child ends strictly later than an enclosing provision.
    for (law, base, suffix, child_path), child_end in provision_cutoffs.items():
        for (olaw, obase, osuffix, anc_path), anc_end in provision_cutoffs.items():
            if (
                law == olaw
                and base == obase
                and suffix == osuffix
                and len(anc_path) < len(child_path)
                and child_path[: len(anc_path)] == anc_path
                and child_end > anc_end
            ):
                raise ValueError(
                    f"Nested provision repeal date {child_end} at {child_path!r} "
                    f"exceeds enclosing repeal {anc_end} at {anc_path!r}"
                )

    for row, target_key, path, change in prepared_rows:
        law, a, p = row["law_id"], row["article"], row["paragraph"]
        authority, aa = row["authority_id"], row["authority_article"]
        first = day_key(all_by_id[law]["effective_date"])
        authority_first = day_key(all_by_id[authority]["effective_date"])
        if not first < change or authority_first > change:
            raise ValueError(f"Invalid commencement/repeal timeline for {row}")
        corpus_end = corpus_endings.get(law)
        if corpus_end is not None and change > corpus_end[0]:
            raise ValueError(f"Provision repeal date exceeds edition end for {row}")
        reason = row.get("end_reason", "repealed")
        if reason not in VALID_END_REASONS:
            raise ValueError(f"Invalid end_reason {reason!r} for {row}")
        base, suffix = target_key[1], target_key[2]
        put_provision((law, 1, base, suffix, path), first, (change, reason))

        # Only exact paragraph-level repeals populate the legacy paragraph-only `windows`/`events`.
        # The legacy table carries paragraph references between current editions.
        if path != (p,) or law not in by_id or authority not in by_id:
            continue
        for para in statutes[law][a].paragraphs:
            ep = norm(law, a, para.para_no)
            put(ep, first, legacy_cutoffs.get(ep))
        # Unlike a current citation, authority may point to an endpoint ending on its start.
        authority_art_key = norm(authority, aa, 0)[:3]
        edges = [r for r in historical_refs
                 if norm(r.target_law_id, r.target_article, r.target_para) == target_key
                 and norm(r.source_law_id, r.source_article, 0)[:3] == authority_art_key]
        candidates = {r.source_para for r in edges}
        parsed_authority = {para.para_no for para in statutes[authority][aa].paragraphs}
        if not candidates <= parsed_authority:
            raise ValueError(f"Missing authority paragraph for {row}")
        # The manifest pins the authority article even if the reference parser
        # cannot uniquely refine its paragraph. 0 denotes the article root.
        source_para = next(iter(candidates)) if len(candidates) == 1 else 0
        ep = norm(authority, aa, source_para)
        put(ep, authority_first, legacy_cutoffs.get(ep))
        events.append((ep, target_key, change))

    return endpoints, events, provision_windows


def render_dated_references(
    corpora, statutes, repeal_rows, historical_refs, *,
    historical_editions=None, edition_events=None,
):
    endpoints, events, provision_windows = collect_dated_reference_data(
        corpora, statutes, repeal_rows, historical_refs,
        historical_editions=historical_editions, edition_events=edition_events,
    )

    def key(law, base, suffix, para):
        return f'⟨{json.dumps(law, ensure_ascii=False)}, {base}, {suffix}, {para}⟩'

    lines = [
        "import CnLaw.Kernel.DatedReference",
        "",
        "-- Auto-generated from explicit corpus metadata, edition events, and partial-repeal records.",
        "namespace CnLaw.DatedReference.Generated",
        "def windows : List Window := [",
    ]
    for t, (start, end) in sorted(endpoints.items()):
        stop = "none" if end is None else f"some {end}"
        lines.append(f"  ⟨{key(*t)}, {start}, {stop}⟩,")
    lines += ["]", "", "def events : List RepealEvent := ["]
    for source, target, d in sorted(events):
        lines.append(f"  ⟨{key(*source)}, {key(*target)}, {d}⟩,")
    lines += ["]", "", "def provisionWindows : List ProvisionWindow := ["]
    for scope_key, (start, ending) in sorted(provision_windows.items()):
        cid, kind_rank, base, suffix, path = scope_key
        cid_lit = json.dumps(cid, ensure_ascii=False)
        if kind_rank == 0:
            scope_expr = f".corpus {cid_lit}"
        else:
            path_expr = "[" + ", ".join(str(x) for x in path) + "]"
            scope_expr = f".provision {cid_lit} ⟨{base}, {suffix}⟩ {path_expr}"
        lines.append(f"  ⟨{scope_expr}, {start}, {_format_ending(ending)}⟩,")
    lines += ["]", "", "end CnLaw.DatedReference.Generated", ""]
    return "\n".join(lines)
