"""Offline screening of manually documented conditions (#1479).

Run python scripts/check_tension_conditions.py [annotations.jsonl] > /tmp/check.jsonl
One result per original candidate in file order. Without annotations all are
pending. See scripts/tests/test_tension_conditions.py for a synthetic record.

Each reviewer supplies candidate_id, reviewer, norm_a and norm_b. On each
side copy the original norm into source, cite a literal basis from its quote,
and give the same variable, unit, scope (all comparable circumstances) and
domain ("rational"). complete=true attests that the bounded interval minus
the listed exceptions fully models that side. Use [] only for no exceptions.
Endpoints are signed integer, decimal or fraction strings with explicit
lower_closed and upper_closed booleans. Discrete or unmodelled conditions
must remain pending (set complete=false for any unknown). Unkeyed reviews
are diagnosed on stderr and cannot supply evidence. Duplicate reviews are
ambiguous. Invalid JSON, nonfinite numbers and duplicate JSON keys are errors.
The reviewer owns interpretation and completeness.
This checks common values only and never establishes a legal conflict.
"""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys

CANDIDATES = (Path(__file__).resolve().parents[1]
              / "results/national_300_norms/norm_tension_candidates.jsonl")
SIDES = ("norm_a", "norm_b")
CONTEXT = ("variable", "unit", "scope", "domain")


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def candidate_id(raw):
    return hashlib.sha256(canonical(raw)).hexdigest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def text(value):
    return isinstance(value, str) and bool(value.strip())


def specified(value):
    return text(value) and value.strip().casefold() not in {
        "?", "？", "-", "unknown", "n/a", "none", "null", "tbd",
        "未知", "未明确", "未说明", "待查", "不明", "不详", "待定", "无",
    }


def number(value):
    require(text(value) and re.fullmatch(r"-?[0-9]+(?:\.[0-9]+|/[1-9][0-9]*)?", value),
            "invalid rational endpoint")
    return Fraction(value)


@dataclass(frozen=True)
class Interval:
    lower: Fraction
    upper: Fraction
    lower_closed: bool
    upper_closed: bool

    @classmethod
    def parse(cls, record):
        require(isinstance(record, dict) and set(record) == {
            "lower", "upper", "lower_closed", "upper_closed"
        }, "unsupported interval")
        lo, hi = number(record["lower"]), number(record["upper"])
        left, right = record["lower_closed"], record["upper_closed"]
        require(type(left) is bool and type(right) is bool, "missing boundary flags")
        require(lo < hi or (lo == hi and left and right), "empty or reversed interval")
        return cls(lo, hi, left, right)

    def contains(self, x):
        return ((self.lower < x or (self.lower_closed and self.lower == x))
                and (x < self.upper or (self.upper_closed and x == self.upper)))


def parse_side(norm, side):
    require(isinstance(norm, dict) and set(norm) == {"article", "kind", "what", "quote", "para"},
            "missing or unsupported norm fields")
    require(all(specified(norm[k]) for k in
            ("article", "kind", "what", "quote")) and type(norm.get("para")) is int
            and norm["para"] > 0, "missing norm evidence")
    require(isinstance(side, dict) and set(side) == {
        "source", "basis", *CONTEXT, "interval", "exceptions", "complete"
    }, "missing or unsupported condition")
    require(canonical(side["source"]) == canonical(norm), "source mismatch")
    require(specified(side["basis"]) and side["basis"] in norm["quote"], "basis mismatch")
    require(side["complete"] is True and all(specified(side[k]) for k in CONTEXT)
            and side["domain"] == "rational", "incomplete or unsupported context")
    require(isinstance(side["exceptions"], list), "unknown exceptions")
    return Interval.parse(side["interval"]), list(map(Interval.parse, side["exceptions"]))


def intersect(a, b, excluded):
    lo, hi = max(a.lower, b.lower), min(a.upper, b.upper)
    if lo > hi:
        return dict(status="disjoint", reason=f"max lower {lo} > min upper {hi}")
    if lo == hi and not (a.contains(lo) and b.contains(lo)):
        return dict(status="disjoint", reason=f"open contact at {lo}")

    # Membership is constant strictly between consecutive endpoints. Check
    # every endpoint separately, including singleton holes between exceptions.
    cuts = {lo, hi}
    for interval in excluded:
        cuts.update(x for x in (interval.lower, interval.upper) if lo < x < hi)
    previous = None
    for end in sorted(cuts):
        probes = [end] if previous is None else [(previous + end) / 2, end]
        for x in probes:
            if a.contains(x) and b.contains(x) and not any(e.contains(x) for e in excluded):
                return dict(status="overlap", witness=str(x))
        previous = end
    return dict(status="disjoint", reason=f"exceptions cover common values within [{lo}, {hi}]")


def evaluate(raw, note):
    return _evaluate(raw, lambda _: (note,))


def _evaluate(raw, lookup):
    """Derive the binding here for both entry points, before looking up reviews."""
    result = {k: raw.get(k) for k in ("law_id", "title_zh", "actor", *SIDES)}
    result["candidate_id"] = candidate_id(raw)
    matches = lookup(result["candidate_id"]) or ()
    if len(matches) > 1:
        return dict(result, status="pending", reason="ambiguous reviews")
    note = matches[0] if matches else None
    try:
        require(all(specified(result[k]) for k in ("law_id", "title_zh", "actor")),
                "missing candidate provenance")
        require(isinstance(note, dict) and set(note) == {"candidate_id", "reviewer", *SIDES}
                and specified(note["reviewer"]), "missing or unsupported review")
        require(note["candidate_id"] == result["candidate_id"], "candidate mismatch")
        a, ea = parse_side(raw.get("norm_a"), note["norm_a"])
        b, eb = parse_side(raw.get("norm_b"), note["norm_b"])
        for key in CONTEXT:
            require(note["norm_a"][key] == note["norm_b"][key], f"{key} mismatch")
        result["review"] = note
        result.update(intersect(a, b, ea + eb))
    except ValueError as exc:
        result.update(status="pending", reason=str(exc))
    return result


def screen(rows, notes):
    reviews = defaultdict(list)
    for index, note in enumerate(notes, 1):
        key = note.get("candidate_id") if isinstance(note, dict) else None
        if not text(key) or not re.fullmatch("[0-9a-f]{64}", key):
            print(f"review {index}: missing or invalid candidate_id", file=sys.stderr)
            continue
        reviews[key].append(note)
    unused = set(reviews)
    for raw in rows:
        result = _evaluate(raw, reviews.get)
        unused.discard(result["candidate_id"])
        yield result
    for key in sorted(unused):
        print(f"unmatched candidate_id: {key}", file=sys.stderr)


def unique_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def read_rows(path):
    with path.open(encoding="utf-8") as stream:
        for index, line in enumerate(stream, 1):
            try:
                row = json.loads(line, object_pairs_hook=unique_object)
                require(isinstance(row, dict), "expected object")
                canonical(row)
            except ValueError as exc:
                raise ValueError(f"{path}:{index}: {exc}") from exc
            yield row


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("annotations", type=Path, nargs="?")
    args = parser.parse_args()
    try:
        annotations = read_rows(args.annotations) if args.annotations else []
        for output in screen(read_rows(CANDIDATES), annotations):
            print(json.dumps(output, ensure_ascii=False, allow_nan=False))
    except (ValueError, OSError) as error:
        parser.error(str(error))
