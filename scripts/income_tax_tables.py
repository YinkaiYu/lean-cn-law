"""Verbatim tax-rate tables in corpus vs. Lean constants (issue #27 item 1).

The two statutory rate tables appended to the *Individual Income Tax Law* were
published as images on the official portal, and the plain-text mirror carried
only their titles and notes.  This module reads the restored table bodies and
checks them at two distinct levels, which must not be conflated:

* Table I (综合所得) is cross-checked against the constants used by
  ``CnLaw.Semantics.IncomeTax.comprehensiveTaxQuickFen``.  Boundaries and rates
  are derived independently from the corpus and the Lean source, so either side
  may fail closed on drift.  This includes the open-ended top bracket: its
  lower bound must equal the preceding bracket's upper bound, so editing
  "超过960000元" to "超过950000元" is rejected.
* Table II (经营所得) has no corresponding Lean tax function.  It is checked
  only for row count, bracket continuity/strict increase and rate monotonicity;
  it is NOT compared with any Lean constant.

The statutory tables contain only three columns (级数 / 全年应纳税所得额 /
税率).  Quick-deduction numbers are enforcement rules, not part of the statute,
and are therefore out of scope for this verbatim-corpus check.
"""
from __future__ import annotations

import pathlib
import re

FEN_PER_YUAN = 100

_TABLE_RE = re.compile(
    r"个人所得税税率表([一二])（(综合所得|经营所得)适用）\s*\n"
    r"(?P<body>(?:\|[^\n]*\n)+)"
)
_ROW_RE = re.compile(r"^\|\s*(\d+)\s*\|\s*([^|]+?)\s*\|\s*(\d+)\s*\|\s*$")

# x ≤ <boundary> then (x * <rate>) / 100 - <quick deduction>
_BRACKET_RE = re.compile(
    r"x\s*≤\s*(\d[\d_]*)\s*then\s*\(x\s*\*\s*(\d+)\)\s*/\s*100\s*-\s*\d[\d_]*"
)
# first bracket has no quick deduction: (x * <rate>) / 100
_FIRST_RE = re.compile(r"if\s*x\s*≤\s*(\d[\d_]*)\s*then\s*\(x\s*\*\s*(\d+)\)\s*/\s*100\b")
# last bracket is open-ended: else (x * <rate>) / 100 - <quick deduction>
_LAST_RE = re.compile(r"else\s*\(x\s*\*\s*(\d+)\)\s*/\s*100\s*-\s*\d[\d_]*")


_LOWER_RE = re.compile(r"超过\s*(\d[\d,]*)\s*元")
_UPPER_RE = re.compile(r"(?:不超过|至)\s*(\d[\d,]*)\s*元")


def _label_bounds(label: str) -> tuple[int, int | None]:
    """Return ``(lower, upper)`` in yuan; ``upper=None`` means open-ended.

    The first bracket reads "不超过X元" (lower 0, upper X), middle brackets
    read "超过X元至Y元的部分" (lower X, upper Y), and the top bracket reads
    "超过X元的部分" (lower X, upper None).  Keeping lower and upper separate
    is what makes an edited top-bracket lower bound detectable: it must equal
    the preceding bracket's upper bound.
    """
    lower_match = _LOWER_RE.search(label)
    upper_match = _UPPER_RE.search(label)
    if lower_match is None and upper_match is None:
        raise ValueError(f"税表级距缺少金额: {label!r}")
    lower = int(lower_match.group(1).replace(",", "")) if lower_match else 0
    upper = int(upper_match.group(1).replace(",", "")) if upper_match else None
    return lower, upper


def parse_corpus_tables(root: pathlib.Path) -> dict[str, list[tuple[int, int]]]:
    """Return ``(upper_bound_yuan, rate_percent)`` rows for both statutory tables.

    Labels are validated while parsing: each bracket's lower bound must equal
    the preceding bracket's upper bound, upper bounds must strictly increase,
    and the final bracket must be open-ended.  This closes the gap where the
    top bracket's lower bound ("超过960000元") used to go unchecked.
    """
    raw = (root / "corpus" / "income_tax_law.md").read_text(encoding="utf-8")
    out: dict[str, list[tuple[int, int]]] = {}
    for match in _TABLE_RE.finditer(raw):
        kind = "comprehensive" if match.group(2) == "综合所得" else "business"
        rows: list[tuple[int, int]] = []
        previous_upper: int | None = None
        for line in match.group("body").splitlines():
            row = _ROW_RE.match(line.strip())
            if row is None:
                continue  # header | 级数 | ... and the |---| separator
            lower, upper = _label_bounds(row.group(2))
            if previous_upper is not None:
                if lower != previous_upper:
                    raise ValueError(
                        f"{kind}税率表级距不连续: 第{len(rows) + 1}档下限 {lower}, "
                        f"上一档上限 {previous_upper}"
                    )
                if upper is not None and upper <= previous_upper:
                    raise ValueError(
                        f"{kind}税率表级距未严格递增: 第{len(rows) + 1}档上限 {upper}, "
                        f"上一档上限 {previous_upper}"
                    )
            # The top bracket is open-ended; reuse its lower bound as the
            # representative upper bound to keep the public row shape stable.
            rows.append((upper if upper is not None else lower, int(row.group(3))))
            previous_upper = upper
        if previous_upper is not None:
            raise ValueError(
                f"{kind}税率表最后一档应为开放区间（超过X元），实际有上限 {previous_upper}"
            )
        out[kind] = rows
    if set(out) != {"comprehensive", "business"}:
        raise ValueError(f"两张法定税率表必须同时有表体，实际解析到: {sorted(out)}")
    return out


def parse_lean_comprehensive(root: pathlib.Path) -> tuple[list[int], list[int]]:
    """Return ``(inner_boundaries_fen, rates)`` from ``comprehensiveTaxQuickFen``."""
    src = (root / "CnLaw" / "Semantics" / "Economic" / "Taxation" / "IncomeTax.lean").read_text(encoding="utf-8")
    start = src.index("def comprehensiveTaxQuickFen")
    end = src.index("def comprehensiveTaxBracketSumFen")
    block = src[start:end]

    first = _FIRST_RE.search(block)
    if first is None:
        raise ValueError("未能解析 comprehensiveTaxQuickFen 第一档")
    boundaries = [int(first.group(1).replace("_", ""))]
    rates = [int(first.group(2))]
    for boundary, rate in _BRACKET_RE.findall(block):
        boundaries.append(int(boundary.replace("_", "")))
        rates.append(int(rate))
    last = _LAST_RE.search(block)
    if last is None:
        raise ValueError("未能解析 comprehensiveTaxQuickFen 最高档")
    rates.append(int(last.group(1)))
    return boundaries, rates


def verify_income_tax_tables(root: pathlib.Path) -> int:
    """Check both corpus tables; return the total number of rows checked.

    Table I is cross-checked against Lean constants.  Table II is checked only
    for structure, bracket continuity and monotonicity, because the repository
    has no Lean tax function for business income.
    """
    tables = parse_corpus_tables(root)
    comp = tables["comprehensive"]
    biz = tables["business"]
    if len(comp) != 7 or len(biz) != 5:
        raise ValueError(
            f"税率表级数应为 7 / 5（综合所得 / 经营所得），实际为 {len(comp)} / {len(biz)}"
        )
    for name, rows in (("综合所得", comp), ("经营所得", biz)):
        # Last bracket is open-ended and repeats the previous boundary in its label.
        bounds = [b for b, _ in rows[:-1]]
        rates = [r for _, r in rows]
        if any(a >= b for a, b in zip(bounds, bounds[1:])):
            raise ValueError(f"{name}税率表级距未严格递增: {bounds}")
        if any(a >= b for a, b in zip(rates, rates[1:])):
            raise ValueError(f"{name}税率表税率未严格递增: {rates}")

    lean_bounds, lean_rates = parse_lean_comprehensive(root)
    corpus_bounds = [amount * FEN_PER_YUAN for amount, _ in comp[:-1]]
    corpus_rates = [rate for _, rate in comp]
    if corpus_bounds != lean_bounds:
        raise ValueError(
            "个税法税率表一（综合所得）级距与 Lean 常量不一致: "
            f"语料(转分)={corpus_bounds}, Lean={lean_bounds}"
        )
    if corpus_rates != lean_rates:
        raise ValueError(
            "个税法税率表一（综合所得）税率与 Lean 常量不一致: "
            f"语料={corpus_rates}, Lean={lean_rates}"
        )
    print(
        f"Verified income-tax rate tables: 综合所得 {len(comp)} brackets "
        "cross-checked against Lean constants (boundaries & rates); "
        f"经营所得 {len(biz)} brackets checked for structure, continuity and "
        f"monotonicity only ({len(comp) + len(biz)} rows total)."
    )
    return len(comp) + len(biz)
