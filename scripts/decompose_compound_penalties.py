#!/usr/bin/env python3
"""Conservative, offline decomposition of existing compound fine records (#1496).

Run ``python scripts/decompose_compound_penalties.py --check`` to reconcile the
catalog, or omit --check for one JSONL envelope per input line on stdout. No
catalog, report, Lean module or solver input is written by this command.

Only two complete fine clauses with one common, explicitly quoted condition are
supported. A multiplier and a monetary cap/range must both occur in the quote,
in the same order and with matching conditions and modalities. Cross-references,
unfinished lists, exceptions of uncertain scope, unsupported sanctions and base
floors ("按...计算") keep the WHOLE row pending, with no partial branches.
Shared context uses a bounded vocabulary of ancillary measures and two checked
authority phrases, not an open-ended match of whatever follows "由". The first
pass accepts only the complete shared-condition literals in DIRECT_CONDITIONS.
Other conditions remain pending even when cond and the quote prefix agree;
that agreement, or an apparently direct verb, alone is not completeness.

"decomposed" describes textual correspondence, NOT legal applicability. In
particular, an unqualified multiplier never acquires the complement of the
other clause's threshold. There is no branch selector or penalty calculator.
All original fields and the exact UTF-8 input line are retained, even for rows
outside the candidate filter. Unsupported spelling/grammar is not guessed.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_INPUT = ROOT / "results/national_300_norms/numeric_penalty_catalog.jsonl"
SCHEMA_VERSION = 1
BASE = r"(?:违法所得|违法经营额|货值金额|业务收入)"
NUMBER = r"[0-9零〇一二两三四五六七八九十百千万点分之.]+"
MODAL = r"(?:可以并处以|可以并处|可以处以|可以处|并处以|并处|处以|处)"
ATOM = (rf"(?:没有{BASE}|{BASE}难以计算|{BASE}(?:在)?{NUMBER}元(?:以上|以下)"
        rf"|(?:{BASE})?不足{NUMBER}元)")
TRIGGER = rf"{ATOM}(?:(?:或者|、){ATOM})*"
MULTIPLE = rf"{BASE}{NUMBER}倍(?:以上{NUMBER}倍)?以下(?:的)?罚款"
FIXED = rf"{NUMBER}元(?:以上{NUMBER}元)?以下(?:的)?罚款"
CLAUSE_RE = re.compile(
    rf"(?:(?P<trigger>{TRIGGER})的，)?(?P<modal>{MODAL})?"
    rf"(?P<penalty>{MULTIPLE}|{FIXED})"
)
MULTIPLE_RE = re.compile(
    rf"(?P<base>{BASE})(?P<first>{NUMBER})倍"
    rf"(?:以上(?P<last>{NUMBER})倍)?以下(?:的)?罚款"
)
FIXED_RE = re.compile(
    rf"(?P<first>{NUMBER})元(?:以上(?P<last>{NUMBER})元)?以下(?:的)?罚款"
)
# This deliberately small literal vocabulary is not a general amt parser.
# It handles the examples and common threshold/cap spellings; everything else
# remains pending. Decimal ASCII literals and Chinese fractions stay exact.
CN_DIGITS = "零一二三四五六七八九"
CN_VALUES = {ch: i for i, ch in enumerate(CN_DIGITS)} | {"〇": 0, "两": 2}
CN_VALUES.update({("" if i == 1 else CN_DIGITS[i]) + "十" +
                  (CN_DIGITS[j] if j else ""): 10 * i + j
                  for i in range(1, 10) for j in range(10)})
CN_VALUES.update({CN_DIGITS[i] + unit: i * factor
                  for i in range(1, 10) for unit, factor in (("百", 100), ("千", 1000))})
MEASURE = r"(?:责令改正并予公告|责令改正|责令停止违法行为|给予警告|没收违法所得)"
# Do not let an arbitrary authority-name wildcard consume a recommendation,
# alternative sanction, subject switch or additional condition.
AUTHORITY = r"(?:由负责专利执法的部门|由国务院信息产业主管部门)"
PREAMBLE_RE = re.compile(
    rf"(?:除依法承担民事责任外，)?(?:{AUTHORITY})?"
    rf"(?:{MEASURE}[，；])*(?:有违法所得的，没收违法所得[，；])?"
)
UNRESOLVED = re.compile(
    r"下列|上述|前述|上列|前[条款项目]|本[条款项目法]|本条例|本办法|本规定|"
    r"有关规定|该[条款项目法]|第.+[条款项]|\.\.\.|…"
)
# A bounded, reviewed context vocabulary. Do not replace these complete phrases
# with verb-prefix wildcards: "未经许可从事前一种业务" still needs its referent.
# The fourth phrase is the explicitly synthetic complete Copyright-pattern
# fixture, not a quotation or silent repair of the truncated Art. 53 record.
DIRECT_CONDITIONS = frozenset({
    "假冒专利",
    "未经许可提供电子认证服务",
    "伪造、变造、买卖管制物项出口许可证件",
    "未经许可复制作品且同时损害公共利益",
})
CONDITION_REFERENCE = re.compile(
    r"下[列述文]|上[列述文]|前[述文面]|以[上下]|该|此|这[些种样]|那[些种样]|"
    r"所[列述指称]|附[表件录]|表[内中]"
)
STR_FIELDS = ("law_id", "title_zh", "department", "article", "kind", "who", "what",
              "amt", "when", "quote")


class Pending(ValueError):
    """The complete row must remain pending, without partial structured facts."""


def exact_number(text: str) -> Fraction:
    """Parse the bounded literal vocabulary, never through floating point."""
    if "分之" in text:
        parts = text.split("分之")
        if len(parts) != 2:
            raise Pending("unsupported_number")
        denominator, numerator = (exact_number(part) for part in parts)
        if denominator <= 0 or denominator.denominator != 1 or numerator.denominator != 1:
            raise Pending("invalid_fraction")
        return numerator / denominator
    if text.endswith("万"):
        return exact_number(text[:-1]) * 10000 if "万" not in text[:-1] else _bad_number()
    if re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", text):
        return Fraction(text)
    if text in CN_VALUES:
        return Fraction(CN_VALUES[text])
    raise Pending("unsupported_number")


def _bad_number() -> Fraction:
    raise Pending("unsupported_number")


def money_fen(text: str) -> int:
    value = exact_number(text) * 100
    if value.denominator != 1:
        raise Pending("sub_fen_amount")
    return value.numerator


def rational(value: Fraction) -> dict:
    return {"numerator": value.numerator, "denominator": value.denominator}


def parse_trigger(text: str, basis: str) -> dict:
    if not text:
        return {"text": "", "kind": "not_stated"}
    # A list separator does NOT in general mean OR (e.g. lower、upper bound).
    # Only this explicit absence/incalculability/low-amount enumeration is
    # supported; other uses leave the whole record pending.
    if "、" in text and not re.fullmatch(
        rf"没有{re.escape(basis)}、{re.escape(basis)}难以计算或者"
        rf"(?:{re.escape(basis)})?不足{NUMBER}元", text
    ):
        raise Pending("ambiguous_trigger_connective")
    alternatives = []
    for atom in re.split(r"或者|、", text):
        if atom.startswith("不足") and not alternatives:
            raise Pending("trigger_basis_or_correspondence_unclear")
        if atom == "没有" + basis:
            alternatives.append({"text": atom, "kind": "absence", "basis": basis})
        elif atom == basis + "难以计算":
            alternatives.append({"text": atom, "kind": "incalculable", "basis": basis})
        else:
            low = re.fullmatch(rf"(?:{re.escape(basis)})?不足({NUMBER})元", atom)
            bounded = re.fullmatch(rf"{re.escape(basis)}(?:在)?({NUMBER})元(以上|以下)", atom)
            if low:
                value, op = money_fen(low[1]), "lt"
            elif bounded:
                value, op = money_fen(bounded[1]), {"以上": "ge", "以下": "le"}[bounded[2]]
            else:
                raise Pending("trigger_basis_or_correspondence_unclear")
            alternatives.append({"text": atom, "kind": "comparison", "basis": basis,
                                 "operator": op, "amount_fen": value})
    return {"text": text, "kind": "any_of", "alternatives": alternatives}


def parse_clause(match: re.Match, basis: str) -> dict:
    text = match["penalty"]
    multiple = MULTIPLE_RE.fullmatch(text)
    fixed = FIXED_RE.fullmatch(text)
    numbers = multiple or fixed
    if numbers is None:
        raise Pending("unsupported_clause")
    if multiple and multiple["base"] != basis:
        raise Pending("different_bases")
    first = exact_number(numbers["first"]) if multiple else money_fen(numbers["first"])
    last = ((exact_number(numbers["last"]) if multiple else money_fen(numbers["last"]))
            if numbers["last"] else None)
    lower, upper = (first, last) if last is not None else (None, first)
    if upper <= 0 or (lower is not None and (lower < 0 or lower > upper)):
        raise Pending("invalid_interval")
    encode = rational if multiple else int
    bounds = {"unit": "multiple" if multiple else "fen",
              "lower": encode(lower) if lower is not None else None,
              "lower_inclusive": True if lower is not None else None,
              "upper": encode(upper), "upper_inclusive": True}
    trigger = parse_trigger(match["trigger"] or "", basis)
    if fixed and trigger["kind"] == "not_stated":
        raise Pending("fixed_trigger_missing")
    return {"kind": "multiple" if multiple else "fixed",
            "basis": basis if multiple else None, "trigger": trigger,
            "modality_text": match["modal"] or "", "bounds": bounds}


def span(text: str, start: int, end: int) -> dict:
    # Offsets are Unicode code points, half-open, in the unmodified field.
    return {"start": start, "end": end, "text": text[start:end]}


def balanced(text: str) -> bool:
    pairs = dict(zip("（(【[《“‘", "）)】]》”’"))
    stack = []
    for char in text:
        if char in pairs:
            stack.append(pairs[char])
        elif char in pairs.values():
            if not stack or stack.pop() != char:
                return False
    return not stack


def decompose(record: dict) -> tuple[list[dict], dict]:
    quote, amount = record["quote"], record["amt"]
    conditions = record["cond"]
    if (not quote.endswith("。") or not balanced(quote) or not conditions or
            any(not balanced(x) for x in conditions) or
            any(CONDITION_REFERENCE.search(x) for x in conditions) or
            any(not x or x[-1] in "，、；：,;:" for x in conditions) or
            UNRESOLVED.search(quote + "".join(conditions))):
        raise Pending("incomplete_or_referenced_conditions")
    if record["exc"] or any(re.search(r"除外|另有规定|但是", x) for x in conditions):
        raise Pending("exception_scope_requires_review")
    if record["when"]:
        raise Pending("temporal_scope_requires_review")
    if len(conditions) != 1 or not quote.startswith(conditions[0] + "的，"):
        raise Pending("shared_condition_correspondence_unclear")
    if conditions[0] not in DIRECT_CONDITIONS:
        raise Pending("unsupported_shared_condition")
    parts = amount.removesuffix("。").split("；")
    if len(parts) != 2:
        raise Pending("not_exactly_two_complete_clauses")
    amount_matches = [CLAUSE_RE.fullmatch(part) for part in parts]
    if any(match is None for match in amount_matches):
        raise Pending("unsupported_or_incomplete_amt")
    quote_matches = list(CLAUSE_RE.finditer(quote))
    if len(quote_matches) != 2 or quote.count("罚款") != 2:
        raise Pending("quote_clause_correspondence_unclear")
    multiple = [MULTIPLE_RE.fullmatch(match["penalty"]) for match in amount_matches]
    bases = [match["base"] for match in multiple if match]
    if len(bases) != 1:
        raise Pending("one_multiplier_and_one_fixed_required")
    basis = bases[0]
    left, right = quote_matches
    before, between, after = quote[:left.start()], quote[left.end():right.start()], quote[right.end():]
    preamble = before[len(conditions[0] + "的，"):]
    if (not before.startswith(conditions[0] + "的，") or
            not PREAMBLE_RE.fullmatch(preamble) or between != "；" or
            after not in ("。", "；构成犯罪的，依法追究刑事责任。")):
        raise Pending("unresolved_scope_or_additional_consequence")
    branches = []
    offset = 0
    for amt_match, quote_match, part in zip(amount_matches, quote_matches, parts):
        branch = parse_clause(quote_match, basis)
        expected = parse_clause(amt_match, basis)
        if not branch["modality_text"]:
            raise Pending("quote_modality_missing")
        if not expected["modality_text"]:
            # The quote, not an implicit default, supplies an omitted modality.
            expected["modality_text"] = branch["modality_text"]
        if branch != expected:
            raise Pending("amt_quote_disagreement")
        branch["quote_span"] = span(quote, quote_match.start(), quote_match.end())
        branch["amt_span"] = span(amount, offset, offset + len(part))
        branches.append(branch)
        offset += len(part) + 1
    if {branch["kind"] for branch in branches} != {"multiple", "fixed"}:
        raise Pending("one_multiplier_and_one_fixed_required")
    context = {"conditions": conditions.copy(), "exceptions": record["exc"].copy(),
               "before": before, "between": between, "after": after,
               "relationship": "textual_conditions_only_no_selection_or_priority"}
    return branches, context


def transform(record: dict) -> dict:
    candidate = record["kind"] == "penalty" and "倍" in record["amt"] and "元" in record["amt"]
    result = {"candidate": candidate, "status": "not_candidate", "reasons": [],
              "branches": [], "context": None, "solver_eligible": False}
    if not candidate:
        return result
    try:
        branches, context = decompose(record)
    except Pending as error:
        result.update(status="needs_review", reasons=[str(error)])
    else:
        result.update(status="decomposed", branches=branches, context=context)
    return result


def unique_object(pairs: list[tuple]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def reject_constant(value: str) -> None:
    raise ValueError(f"non-finite JSON number: {value}")


def decode_record(raw: bytes, line: int) -> tuple[str, dict]:
    try:
        text = raw.decode("utf-8")
        record = json.loads(text, object_pairs_hook=unique_object, parse_constant=reject_constant)
        if not isinstance(record, dict):
            raise ValueError("expected a JSON object")
        if any(not isinstance(record.get(key), str) for key in STR_FIELDS):
            raise ValueError("missing or non-string catalog field")
        if type(record.get("para")) is not int or record["para"] < 1:
            raise ValueError("para must be a positive integer")
        for key in ("cond", "exc"):
            if not isinstance(record.get(key), list) or not all(isinstance(x, str) for x in record[key]):
                raise ValueError(f"{key} must be a list of strings")
        return text, record
    except (ValueError, UnicodeError) as error:
        raise ValueError(f"line {line}: {error}") from error


def catalog(data: bytes) -> list[dict]:
    result = []
    # Split on LF only: Python str.splitlines would split JSON string content
    # containing U+2028/U+2029, changing the catalog's physical line identities.
    lines = data.split(b"\n")
    if lines[-1] == b"":
        lines.pop()
    for line, raw in enumerate(lines, 1):
        raw += b"\n" if line < len(lines) or data.endswith(b"\n") else b""
        text, record = decode_record(raw, line)
        result.append({"schema_version": SCHEMA_VERSION, "line": line,
                       "raw_line": text, "line_sha256": hashlib.sha256(raw).hexdigest(),
                       "record": record, **transform(record)})
    return result


def render(rows: list[dict]) -> bytes:
    return "".join(json.dumps(row, ensure_ascii=False, sort_keys=True, allow_nan=False,
                              separators=(",", ":")) + "\n" for row in rows).encode("utf-8")


def reconcile(data: bytes, rows: list[dict]) -> dict:
    restored = b"".join(row["raw_line"].encode("utf-8") for row in rows)
    if restored != data:
        raise ValueError("input line conservation failed")
    for line, row in enumerate(rows, 1):
        raw = row["raw_line"].encode("utf-8")
        if row["line"] != line or row["line_sha256"] != hashlib.sha256(raw).hexdigest():
            raise ValueError(f"line {line}: provenance mismatch")
        if decode_record(raw, line)[1] != row["record"]:
            raise ValueError(f"line {line}: original record changed")
        if row["solver_eligible"] or (row["status"] != "decomposed" and row["branches"]):
            raise ValueError(f"line {line}: unsafe partial result")
    counts = Counter(row["status"] for row in rows)
    return {"input_sha256": hashlib.sha256(data).hexdigest(), "rows": len(rows),
            "candidates": sum(row["candidate"] for row in rows),
            "decomposed": counts["decomposed"], "needs_review": counts["needs_review"],
            "not_candidate": counts["not_candidate"], "conservation": True,
            "output_sha256": hashlib.sha256(render(rows)).hexdigest()}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--input", type=Path, default=DEFAULT_INPUT, help="existing UTF-8 JSONL catalog")
    parser.add_argument("--check", action="store_true", help="check conservation and determinism; print summary only")
    args = parser.parse_args(argv)
    try:
        # Materialize before emitting anything: a bad later line cannot leave a
        # misleading successful prefix on stdout. The input is only read.
        data = args.input.read_bytes()
        rows = catalog(data)
        summary = reconcile(data, rows)
        payload = render(rows)
        if args.check:
            if payload != render(catalog(data)):
                raise ValueError("repeat run differs")
            summary["deterministic"] = True
            payload = (json.dumps(summary, ensure_ascii=False, sort_keys=True) + "\n").encode("utf-8")
        sys.stdout.buffer.write(payload)
        return 0
    except (OSError, ValueError) as error:
        print(f"compound-penalties: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
