#!/usr/bin/env python3
"""Audit a #974 Norm evaluation JSON report offline.

用法  python scripts/norm_gold_errors.py report.json

按评测日期、语料 ID 和 SHA-256 分组，保留各位置的条号、增设号、路径及
两侧原始行号。prediction 的原因合计为 FP，gold 的原因合计为 FN。
fields 按侧统计差异示例中的字段出现次数，一行可列多个字段，也可被
多行引用。示例不增加错误数或命中数。重复预测只计一次 FP。

只检查报告内部一致性，无法验证原始规则、标注质量、比较示例的最优性
或输入范围是否穷尽。成功时向标准输出写 JSON，无效报告退出 1。
"""
import argparse
from collections import Counter
from datetime import date
from fractions import Fraction
import json
from pathlib import Path
import re


FIELDS = "kind who what quote when amt scope cond exc external_facts refs".split()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def keys(obj, names):
    require(isinstance(obj, dict) and obj.keys() == set(names.split()),
            f"expected object with keys {names}")


def number(n, minimum=0):
    require(type(n) is int and n >= minimum, f"expected integer >= {minimum}")
    return n


def location(pos):
    keys(pos, "as_of source matches false_positives false_negatives")
    day, src = pos["as_of"], pos["source"]
    require(isinstance(day, str) and date.fromisoformat(day).isoformat() == day, "invalid as_of")
    keys(src, "corpus sha256 article suffix path")
    corpus, digest, path = src["corpus"], src["sha256"], src["path"]
    require(isinstance(corpus, str) and re.fullmatch(r"[a-zA-Z0-9_-]+", corpus), "invalid corpus")
    require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest), "invalid sha256")
    require(isinstance(path, list) and len(path) <= 3, "invalid path")
    return ((day, corpus, digest),
            (number(src["article"]), number(src["suffix"]), tuple(number(n, 1) for n in path)))


def index_rows(rows, side, seen):
    result = {}
    for row in rows:
        key = side + "_line"
        require(isinstance(row, dict) and key in row, f"missing {key}")
        line = number(row[key], 1)
        require(line not in seen, f"reused {side} line {line}")
        seen.add(line)
        result[line] = row
    return result


def check_errors(rows, side, opposite, matched):
    other = "gold" if side == "prediction" else "prediction"
    for line, row in rows.items():
        key = side + "_line"
        if side == "prediction" and row.get("reason") == "duplicate_prediction":
            keys(row, "prediction_line reason first_line")
            first = number(row["first_line"], 1)
            require(first < line and (first in matched or first in rows
                    and rows[first].get("reason") != "duplicate_prediction"),
                    f"invalid first_line for prediction {line}")
            continue

        if not opposite:
            keys(row, key + " reason")
            reason = f"no_remaining_{other}" if matched else f"no_{other}_at_position"
            require(row["reason"] == reason, f"expected {reason} at {side} line {line}")
            continue

        compare = f"compare_{other}_line"
        keys(row, f"{key} reason {compare} fields")
        require(row["reason"] == "field_mismatch", f"expected mismatch at {side} line {line}")
        fields = row["fields"]
        require(isinstance(fields, list) and fields and fields == [f for f in FIELDS if f in fields], "invalid mismatch fields")
        target = opposite.get(number(row[compare], 1))
        require(target is not None, f"invalid {compare} at {side} line {line}")


def check_position(pos, seen):
    hits, fp, fn = pos["matches"], pos["false_positives"], pos["false_negatives"]
    require(all(isinstance(rows, list) for rows in (hits, fp, fn)) and (hits or fp or fn),
            "expected three arrays and a nonempty position")
    for hit in hits:
        keys(hit, "gold_line prediction_line")
    predictions = index_rows(hits, "prediction", seen["prediction"])
    gold = index_rows(hits, "gold", seen["gold"])
    extras = index_rows(fp, "prediction", seen["prediction"])
    missed = index_rows(fn, "gold", seen["gold"])
    originals = {n: row for n, row in extras.items() if row.get("reason") != "duplicate_prediction"}
    check_errors(extras, "prediction", missed, predictions)
    check_errors(missed, "gold", originals, gold)

    if originals and missed:
        check_examples(originals, missed, "gold", "prediction")
        check_examples(missed, originals, "prediction", "gold")


def check_examples(rows, opposite, other, side):
    # Both sides have validated references. The example's own choice cannot
    # be farther away. Ties use rule order (array order), not line numbers.
    order = {line: i for i, line in enumerate(rows)}
    for line, row in rows.items():
        target = opposite[row[f"compare_{other}_line"]]
        back = target[f"compare_{side}_line"]
        require((len(target["fields"]), order[back]) <= (len(row["fields"]), order[line]),
                f"inconsistent example at {side} line {line}")
        if back == line:
            require(target["fields"] == row["fields"], "different fields for the same pair")


def summary(positions):
    counts = dict(tp=sum(len(p["matches"]) for p in positions))
    for side, name, category in (("prediction", "fp", "false_positives"),
                                 ("gold", "fn", "false_negatives")):
        reasons, fields = Counter(), Counter()
        for pos in positions:
            for row in pos[category]:
                reasons[row["reason"]] += 1
                fields.update(row.get("fields", []))
        counts[name] = sum(reasons.values())
        counts[side] = dict(reasons=reasons, fields=fields)
    return counts


def check_ratio(ratio, hits, total, name):
    keys(ratio, "numerator denominator value")
    expected = str(Fraction(hits, total)) if total else None
    require(number(ratio["numerator"]) == hits and number(ratio["denominator"]) == total
            and ratio["value"] == expected, f"inconsistent {name}")


def analyze(report):
    keys(report, "scope rule_fields positions tp fp fn precision recall")
    require(report["scope"] == "all_input_rows" and report["rule_fields"] == FIELDS,
            "unsupported scope or rule_fields")
    positions = report["positions"]
    require(isinstance(positions, list), "expected positions array")
    groups = {}
    seen = {"gold": set(), "prediction": set()}
    for index, pos in enumerate(positions):
        try:
            source, point = location(pos)
            group = groups.setdefault(source, {})
            require(point not in group, "duplicate position")
            check_position(pos, seen)
            group[point] = pos
        except ValueError as exc:
            raise ValueError(f"positions[{index}]: {exc}") from exc

    sources = []
    for (day, corpus, digest), group in sorted(groups.items()):
        details = [dict(**pos, counts=summary([pos])) for _, pos in sorted(group.items())]
        sources.append(dict(as_of=day, corpus=corpus, sha256=digest, positions=details,
                            **summary(details)))
    totals = summary(positions)
    for name in ("tp", "fp", "fn"):
        require(number(report[name]) == totals[name] == sum(s[name] for s in sources),
                f"inconsistent {name}")
    check_ratio(report["precision"], totals["tp"], len(seen["prediction"]), "precision")
    check_ratio(report["recall"], totals["tp"], len(seen["gold"]), "recall")
    return dict(by_source=sources, **totals)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.report.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
        result = analyze(data)
    except (OSError, ValueError, RecursionError) as exc:
        parser.exit(1, f"invalid report: {exc!a}\n")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
