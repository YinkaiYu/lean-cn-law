"""Build edition windows and provision-to-provision changes from the checked corpus."""

import json

from dated_references import day_key
from parsers import article_parts, child_paths


def lean_string(value):
    return json.dumps(value, ensure_ascii=False)


def lean_list(values):
    return "[" + ", ".join(values) + "]"


def _checked_history_rows(editions, archived, articles, events):
    meta = {entry["id"]: entry for entry in editions}
    if len(meta) != len(editions):
        raise ValueError("Corpus and historical edition IDs must be unique")
    starts = {key: day_key(entry["effective_date"]) for key, entry in meta.items()}
    inventory = {
        (corpus, *article_parts(a.article_no)): a
        for corpus, rows in articles.items() for a in rows
    }

    def render_position(position, allowed, location):
        if not isinstance(position, list) or len(position) != 4:
            raise ValueError(f"Invalid provision position in {location}: {position}")
        ident, base, suffix, path = position
        if not isinstance(ident, str) or not ident:
            raise ValueError(f"Invalid edition ID in {location}: {ident}")
        # Unnumbered bodies use (0, 0). Check types before Python equates False and 0.
        if (type(base) is not int or base < 0 or type(suffix) is not int or suffix < 0
                or (base == 0 and suffix != 0)):
            raise ValueError(f"Invalid article number in {location}: {position}")
        if not isinstance(path, list) or any(type(n) is not int or n <= 0 for n in path):
            raise ValueError(f"Invalid path in {location}: {path}")
        article = inventory.get((ident, base, suffix))
        if ident not in allowed or not article:
            raise ValueError(f"Unknown edition or article in {location}: {position}")
        paths = [[], *([p.para_no] for p in article.paragraphs), *child_paths(article)]
        if path not in paths:
            raise ValueError(f"Unknown path in {location}: {position}")
        return (f"⟨{lean_string(ident)}, {lean_string(meta[ident]['sha256'])}, "
                f"⟨{base}, {suffix}⟩, {path}⟩")

    def render_change_side(positions, allowed, event_id, change_index, side):
        location = f"{event_id} at changes[{change_index}].{side}"
        if not isinstance(positions, list):
            raise ValueError(f"Invalid provision positions in {location}: {positions}")
        seen = {}
        rendered = []
        for position_index, position in enumerate(positions):
            rendered.append(render_position(position, allowed, f"{location}[{position_index}]"))
            ident, base, suffix, path = position
            key = (ident, base, suffix, tuple(path))
            if key in seen:
                raise ValueError(
                    f"Duplicate provision position in {event_id} at "
                    f"changes[{change_index}].{side}[{position_index}] "
                    f"(already at {side}[{seen[key]}]): {position}"
                )
            seen[key] = position_index
        return list(seen), lean_list(rendered)

    old_ends = {}
    # Current editions already have a recorded commencement date, even when
    # their legislative history has not been ingested. Archived editions still
    # need an explicit event; do not guess an open-ended historical interval.
    archived_ids = {entry["id"] for entry in archived}
    histories = set(meta) - archived_ids
    seen_events = set()
    introduced = set()
    event_rows = []
    for event in events:
        ident = event["event_id"]
        kind = event["kind"]
        decided, effective = day_key(event["decided"]), day_key(event["effective"])
        old, new = event["old_editions"], event["new_editions"]
        if (ident in seen_events or kind not in {"enactment", "amendment", "repeal", "expiry"}
                or decided > effective or not (old or new) or set(old) & set(new)):
            raise ValueError(f"Invalid legislative event {ident}")
        seen_events.add(ident)
        if ((kind == "amendment" and not (old and new)) or (kind == "enactment" and old)
                or (kind in {"expiry", "repeal"} and new)
                or len(set(old)) != len(old) or len(set(new)) != len(new)):
            raise ValueError(f"Invalid old and new edition sets for {ident}")
        if any(key not in meta for key in old + new):
            raise ValueError(f"Missing edition metadata for {ident}")
        if any(starts[key] != effective for key in new):
            raise ValueError(f"New edition effective date disagrees with {ident}")
        if any(key in old_ends or starts[key] >= effective for key in old):
            raise ValueError(f"Invalid or duplicate end date for {ident}")
        if introduced.intersection(new):
            raise ValueError(f"An edition is introduced by multiple events: {ident}")
        introduced.update(new)
        histories.update(old + new)
        end_reason = {"amendment": "superseded", "repeal": "repealed", "expiry": "expired"}
        for key in old:
            if kind not in end_reason:
                raise ValueError("Enactment cannot terminate a previous edition")
            old_ends[key] = f"some ({effective}, .{end_reason[kind]})"
        if not isinstance(event.get("changes"), list):
            raise ValueError(f"Expected an array in {ident} at changes")
        changes = []
        seen_links = {}
        for change_index, change in enumerate(event["changes"]):
            if not isinstance(change, dict):
                raise ValueError(f"Invalid change in {ident} at changes[{change_index}]")
            before_keys, before = render_change_side(change.get("from"), old, ident, change_index, "from")
            after_keys, after = render_change_side(change.get("to"), new, ident, change_index, "to")
            if not (before_keys or after_keys):
                raise ValueError(f"Empty provision change in {ident} at changes[{change_index}]")
            # Event.successors expands each change to all before/after pairs.
            # Reusing one endpoint is valid for splits/mergers; repeating a pair
            # is not. None also gives insertions and removals a unique link key.
            for source in before_keys or [None]:
                for target in after_keys or [None]:
                    link = (source, target)
                    if link in seen_links:
                        raise ValueError(
                            f"Duplicate provision link in {ident} at changes[{change_index}] "
                            f"(already at changes[{seen_links[link]}]): {source} -> {target}"
                        )
                    seen_links[link] = change_index
            changes.append(f"⟨{before}, {after}⟩")
        insertions = {target for source, target in seen_links if source is None}
        removals = {source for source, target in seen_links if target is None}
        for source, target in seen_links:
            if source is not None and target is not None and (source in removals or target in insertions):
                raise ValueError(f"Conflicting insertion or removal in {ident}: {source} -> {target}")
        authority = "none"
        if "authority_position" in event:
            authority = "some " + render_position(
                event["authority_position"], meta, f"{ident} at authority_position"
            )
        event_rows.append(
            f"  {{ id := {lean_string(ident)}, kind := .{kind}, decided := {decided}, "
            f"effective := {effective},\n    source := {lean_string(event['source_url'])}, "
            f"authority := {authority},\n    oldEditions := {lean_list(map(lean_string, old))}, "
            f"newEditions := {lean_list(map(lean_string, new))},\n    changes := {lean_list(changes)} }}"
        )

    version_rows = []
    for key in sorted(meta):
        entry = meta[key]
        law = entry.get("historical_edition_of", key)
        if law not in meta:
            raise ValueError(f"Unknown instrument for edition {key}: {law}")
        if key not in histories:
            continue
        version_rows.append(
            f"  ⟨{lean_string(law)}, {lean_string(key)}, {lean_string(entry['sha256'])}, "
            f"{starts[key]}, {old_ends.get(key, 'none')}⟩"
        )
    return version_rows, event_rows


def validate_history(editions, archived, articles, events):
    """Apply the generator's edition, event and provision integrity checks."""
    _checked_history_rows(editions, archived, articles, events)


def render_history(editions, archived, articles, events, modules):
    version_rows, event_rows = _checked_history_rows(editions, archived, articles, events)
    imports = [f"import CnLaw.Generated.{modules[c['id']]}" for c in archived]
    return "\n".join([
        "-- Generated from corpus/manifest.json and corpus/edition_events.json.",
        "import CnLaw.Kernel.Edition", *imports, "", "namespace CnLaw.Generated.EditionHistory",
        "open CnLaw.Edition", "", "def versions : List Version := [",
        ",\n".join(version_rows) + "]", "", "def events : List Event := [",
        ",\n".join(event_rows) + "]", "", "def archivedStatutes : List Statute :=",
        "  " + lean_list(f"CnLaw.Generated.{modules[c['id']]}.statute" for c in archived),
        "", "end CnLaw.Generated.EditionHistory", "",
    ])
