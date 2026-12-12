"""离线核对数值目录。默认向标准输出逐行写 JSON，--check 仅输出汇总。

interval 只描述 amt 的字面边界。原文可能另含适用条件，即使结构化条件为空也须核对。
金额用整数分，比例与倍数用最简分数，期限不折算。复杂分支整行待核。

Offline lexical extraction from the entire amt field. A point describes the
literal value only, never applicability or the fine owed. Source fields stay
in source. Missing bounds are null. All records need contextual review, including those with no explicit conditions.
No solver input or rule IDs are produced.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "results/national_300_norms/numeric_penalty_catalog.jsonl"
REPORT = ROOT / "reports/national_300_norm_coverage.json"
DIGITS = "零一二三四五六七八九"
NUMBER = r"(?:[0-9]+(?:\.[0-9]+)?[万亿]?|[零一二两三四五六七八九十百千万亿]+(?:点[零一二三四五六七八九]+[万亿]?)?)"
ATOM = rf"(?:{NUMBER}分之{NUMBER}|{NUMBER}(?:元|倍|[%％‰]|年|个月|月|个工作日|工作日|日|天|周|小时|分钟))"
LOWER = {"不低于": True, "不少于": True, "不得少于": True, "至少": True,
         "超过": False, "大于": False, "高于": False}
UPPER = {"不超过": True, "不得超过": True, "至多": True,
         "不满": False, "不足": False, "少于": False, "低于": False, "小于": False}


def integer(s: str) -> int:
    """Parse explicit Chinese place values. Reject shorthand such as 一万二."""
    if s == "十":
        return 10
    if len(s) == 1:
        return 2 if s == "两" else DIGITS.index(s)
    for symbol, scale in (("亿", 10**8), ("万", 10000), ("千", 1000), ("百", 100), ("十", 10)):
        if symbol not in s:
            continue
        left, _, right = s.partition(symbol)
        if symbol in right or (not left and scale != 10) or (left == "两" and scale == 10):
            raise ValueError
        high = integer(left) if left else 1
        if not 0 < high < (10000 if scale >= 10000 else 10):
            raise ValueError
        if not right:
            return high * scale
        tail = right.removeprefix("零")
        if not tail or tail.startswith(("零", "十")) or tail == "两":
            raise ValueError
        low = integer(tail)
        if not 0 < low < scale or (low < scale // 10) != right.startswith("零"):
            raise ValueError
        return high * scale + low
    raise ValueError


def number(s: str) -> Fraction:
    if not s[0].isascii() and "点" not in s:
        return Fraction(integer(s))
    scale = {"万": 10000, "亿": 100000000}.get(s[-1], 1)
    if scale != 1:
        s = s[:-1]
    if "点" in s:
        whole, digits = s.split("点")
        if whole.endswith(("万", "亿")):
            raise ValueError
        s = str(integer(whole)) + "." + "".join(str(DIGITS.index(d)) for d in digits)
    return Fraction(s) * scale


def atom(s: str) -> tuple[str, Fraction]:
    if "分之" in s:
        denominator, numerator = s.split("分之")
        scale = {"百": 100, "千": 1000, "万": 10000}.get(denominator)
        return "ratio", number(numerator) / (scale or number(denominator))
    amount, unit = re.fullmatch(rf"({NUMBER})(.+)", s).groups()
    value = number(amount)
    if unit == "倍":
        return "multiple", value
    if unit in ("%", "％", "‰"):
        return "ratio", value / (1000 if unit == "‰" else 100)
    if unit == "元":
        value *= 100
        unit = "fen"
    if value.denominator != 1:
        raise ValueError
    return unit, value


def endpoint(value: Fraction, closed: bool, unit: str) -> dict:
    if unit in ("ratio", "multiple"):
        return {"numerator": value.numerator, "denominator": value.denominator, "closed": closed}
    return {"value": value.numerator, "closed": closed}


def parse_amount(text: str) -> dict | None:
    """Accept only a complete point, one-sided bound or ordered interval."""
    if not text or len(text) > 180:
        return None
    match = re.fullmatch(r"(违法所得|违法经营额|货值金额)?(.+?)(?:的?罚[款金])?", text)
    if not match:
        return None
    base, expression = match.groups()
    try:
        # Both endpoints must state their units. No propagation across a range.
        pair = re.fullmatch(rf"({ATOM})(以上|至)(不满|不足|低于)?({ATOM})(以下)?", expression)
        prefixed = re.fullmatch(rf"({'|'.join(LOWER)})({ATOM})且?({'|'.join(UPPER)})({ATOM})", expression)
        if pair or prefixed:
            if prefixed:
                start, a, end, b = prefixed.groups()
                left_closed, right_closed = LOWER[start], UPPER[end]
            else:
                a, join, strict, b, suffix = pair.groups()
                if join == "至" and (strict or suffix):
                    return None
                if join == "以上" and bool(strict) == bool(suffix):
                    return None
                left_closed, right_closed = True, not strict
            unit, low = atom(a)
            other, high = atom(b)
            if unit != other or low > high or (low == high and not (left_closed and right_closed)):
                return None
            lower = endpoint(low, left_closed, unit)
            upper = endpoint(high, right_closed, unit)
        else:
            operators = LOWER | UPPER
            single = re.fullmatch(rf"({'|'.join(operators)})?({ATOM})(以上|以下|以内|内)?", expression)
            if not single:
                return None
            prefix, literal, suffix = single.groups()
            if prefix and suffix:
                return None
            unit, value = atom(literal)
            bound = endpoint(value, operators.get(prefix, True), unit)
            lower = None if prefix in UPPER or suffix in ("以下", "以内", "内") else bound
            upper = None if prefix in LOWER or suffix == "以上" else bound
        interval = {"unit": unit, "lower": lower, "upper": upper}
        if base:
            if unit not in ("multiple", "ratio"):
                return None
            interval["base"] = base
        if text.endswith(("罚款", "罚金")) and unit not in ("fen", "multiple", "ratio"):
            return None
        return interval
    except (ValueError, ZeroDivisionError):
        return None


def normalize(row: dict, line: int) -> dict:
    for key in ("law_id", "title_zh", "department", "article", "kind", "who", "what", "quote", "amt", "when"):
        if not isinstance(row.get(key), str) or (key not in ("amt", "when") and not row[key].strip()):
            raise ValueError(f"line {line}: invalid {key}")
    if type(row.get("para")) is not int or row["para"] < 1:
        raise ValueError(f"line {line}: invalid para")
    for key in ("cond", "exc"):
        if not isinstance(row.get(key), list) or not all(isinstance(v, str) and v.strip() for v in row[key]):
            raise ValueError(f"line {line}: invalid {key}")
    interval = parse_amount(row["amt"])
    reasons = [key for key in ("cond", "exc", "when") if row[key]]
    if interval is None:
        reasons.append("unsupported_or_compound" if row["amt"] else "missing_amt")
    elif interval["unit"] in ("multiple", "ratio"):
        reasons.append("base_required")
    return {"line": line, "source": row, "interval": interval,
            "review_reasons": reasons or ["source_context_unverified"]}


def unique_fields(pairs: list[tuple]) -> dict:
    row = {}
    for key, value in pairs:
        if key in row:
            raise ValueError(f"duplicate key: {key}")
        row[key] = value
    return row


def read_catalog(path: Path, expected: int) -> list[dict]:
    records = []
    with path.open(encoding="utf-8") as stream:
        for line, raw in enumerate(stream, 1):
            try:
                row = json.loads(raw, object_pairs_hook=unique_fields)
            except ValueError as error:
                raise ValueError(f"line {line}: {error}") from error
            if not isinstance(row, dict):
                raise ValueError(f"line {line}: expected object")
            records.append(normalize(row, line))
    if type(expected) is not int or expected <= 0 or len(records) != expected:
        raise ValueError(f"expected {expected} rows, got {len(records)}")
    return records


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="validate and count without exporting JSONL")
    args = parser.parse_args()
    try:
        expected = json.loads(REPORT.read_text(encoding="utf-8"))["totals"]["numeric_penalty_rules"]
        records = read_catalog(CATALOG, expected)
    except (OSError, KeyError, TypeError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    if args.check:
        units = Counter(r["interval"]["unit"] if r["interval"] else "unparsed" for r in records)
        reasons = Counter(reason for r in records for reason in r["review_reasons"])
        print(json.dumps({"rows": len(records), "units": units, "review_reasons": reasons},
                         ensure_ascii=False, sort_keys=True))
    else:
        for record in records:
            print(json.dumps(record, ensure_ascii=False, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
