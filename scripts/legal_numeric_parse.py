"""Shared syntax for numerical comparison candidates, not a legal interpretation."""
from dataclasses import dataclass
from fractions import Fraction
import re

CN_DIG = {
    "零": 0, "〇": 0, "一": 1, "二": 2, "两": 2,
    "三": 3, "四": 4, "五": 5, "六": 6, "七": 7, "八": 8, "九": 9,
}

CN_UNIT = {"十": 10, "百": 100, "千": 1000, "万": 10000, "亿": 100000000}

CN_N = r"[一二三四五六七八九十百千万亿两零〇0-9]+(?:\.[0-9]+|点[零一二三四五六七八九]+)?"

CN_INT_N = r"[一二三四五六七八九十百千万亿两零〇0-9]+"

def parse_cn_number(text: str) -> Fraction | None:
    """Parse Chinese or Arabic integer/decimal numerals into an exact Fraction."""
    s = text.strip()
    if not s:
        return None
    if re.fullmatch(r"\d+(?:\.\d+)?", s):
        return Fraction(s)
    m = re.fullmatch(r"(\d+(?:\.\d+)?)(十|百|千|万|亿)", s)
    if m:
        return Fraction(m.group(1)) * CN_UNIT[m.group(2)]
    if "点" in s:
        left, right = s.split("点", 1)
        left_val = parse_cn_number(left)
        if left_val is None or not right:
            return None
        digits = "".join(str(CN_DIG[ch]) for ch in right if ch in CN_DIG)
        if len(digits) != len(right):
            return None
        return left_val + Fraction(int(digits), 10 ** len(digits))
    total = 0
    section = 0
    num = 0
    seen = False
    for ch in s:
        if ch in CN_DIG:
            num = CN_DIG[ch]
            seen = True
        elif ch in ("十", "百", "千"):
            if num == 0 and ch == "十":
                num = 1
            section += num * CN_UNIT[ch]
            num = 0
            seen = True
        elif ch in ("万", "亿"):
            section += num
            if section == 0:
                section = 1
            total += section * CN_UNIT[ch]
            section = 0
            num = 0
            seen = True
        else:
            return None
    return Fraction(total + section + num) if seen else None

def comparison_patterns(val_re: str) -> tuple[tuple[str, str], ...]:
    """Pair the existing scanner's boundary vocabulary with a caller's value shape."""
    return (
        (rf"(?<!不)(?<!不得)(?:超过|高于|多于|大于){val_re}", ">"),
        (rf"(?<!不)(?<!不得)(?:低于|少于|不满|不足|未满|未达到|小于){val_re}", "<"),
        (rf"(?:达到|满|年满|已满){val_re}(?:以上)?", ">="),
        (rf"{val_re}以上", ">="),
        (rf"{val_re}(?:以下|以内)", "<="),
        (rf"(?:不超过|不得超过|不高于|不多于){val_re}", "<="),
        (rf"(?:不少于|不得少于|不低于|不小于){val_re}", ">="),
    )

@dataclass(frozen=True)
class Token:
    op: str
    amount: int
    unit: str
    span: tuple[int, int]
    text: str

# Full-token patterns, using the M3.4 comparison vocabulary. The context that
# determines the quantity or period being constrained comes from the caller.
QUANTITY = rf"(?P<num>{CN_N})(?P<unit>个工作日|工作日|个月|日|天|元|人|名)"
UNITS = {"日": "calendarDay", "天": "calendarDay", "个月": "calendarMonth",
         "工作日": "workingDay", "个工作日": "workingDay",
         "元": "yuan", "人": "count", "名": "count"}

def parse_at(text: str, start: int, end: int) -> Token | None:
    if not 0 <= start < end <= len(text):
        return None
    quote = text[start:end]
    # A selected span must not drop a negation from its comparison word.
    # Leave wider syntactic scope to human review, not this token parser.
    if text[:start].rstrip().endswith(("不", "未", "不得", "不能", "无须", "无需")):
        return None
    forms = [(pattern, {"<": "lt", "<=": "le", ">": "gt", ">=": "ge"}[op])
             for pattern, op in comparison_patterns(QUANTITY)]
    for form, op in forms:
        if m := re.fullmatch(form, quote):
            v = parse_cn_number(m["num"])
            if v is not None and v.denominator == 1 and v >= 0:
                return Token(op, int(v), UNITS[m["unit"]], (start, end), quote)
    return None
