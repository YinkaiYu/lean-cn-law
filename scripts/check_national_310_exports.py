"""Reconcile the national static audit CSV, JSONL, and summary offline."""

from __future__ import annotations

import argparse
import csv
import json
import re
import sys
from collections import Counter
from datetime import date
from pathlib import Path
from typing import Any

DEFAULT_EXPORT_DIR = Path(__file__).resolve().parents[1] / "results" / "national_310"

# Match the clean_rows projection in national_batch_audit.py. Keep the checker
# independent so it can also detect unintended changes to the export contract.
COLUMNS = (
    "id", "family", "kind", "basis", "department", "citation", "official_url",
    "words", "target_citation", "explanation", "lean_decl", "as_of",
)
GROUP_FIELDS = ("family", "kind", "basis", "department")
FAULT_ID = re.compile(r"[0-9a-f]{12}")

FaultRow = dict[str, str]


def unique_json_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def reject_json_constant(token: str) -> None:
    raise ValueError(f"invalid JSON constant {token!r}")


def parse_json_object(text: str, location: str) -> dict[str, Any]:
    try:
        value = json.loads(
            text, object_pairs_hook=unique_json_object, parse_constant=reject_json_constant,
        )
    except RecursionError as exc:
        raise ValueError(f"{location}: JSON nesting too deep") from exc
    except ValueError as exc:
        raise ValueError(f"{location}: {exc}") from exc
    if not isinstance(value, dict):
        raise ValueError(f"{location}: expected a JSON object")
    return value


def index_row(rows: dict[str, FaultRow], row: FaultRow, location: str) -> None:
    fault_id = row["id"]
    if not FAULT_ID.fullmatch(fault_id):
        raise ValueError(f"{location}: invalid fault ID {fault_id!r}")
    if fault_id in rows:
        raise ValueError(f"{location}: duplicate fault ID {fault_id!r}")
    rows[fault_id] = row


def read_csv_rows(path: Path) -> dict[str, FaultRow]:
    rows: dict[str, FaultRow] = {}
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.reader(stream, strict=True)
        try:
            if next(reader, []) != list(COLUMNS):
                raise ValueError(f"{path}: expected CSV header {','.join(COLUMNS)}")
            for cells in reader:
                location = f"{path}:{reader.line_num}"
                if len(cells) != len(COLUMNS):
                    raise ValueError(f"{location}: expected {len(COLUMNS)} CSV fields, got {len(cells)}")
                index_row(rows, dict(zip(COLUMNS, cells)), location)
        except csv.Error as exc:
            raise ValueError(f"{path}:{reader.line_num}: invalid CSV: {exc}") from exc
        except UnicodeError as exc:
            raise ValueError(f"{path}: invalid UTF-8: {exc}") from exc
    return rows


def read_jsonl_rows(path: Path) -> dict[str, FaultRow]:
    rows: dict[str, FaultRow] = {}
    with path.open(encoding="utf-8") as stream:
        try:
            for number, line in enumerate(stream, start=1):
                location = f"{path}:{number}"
                row = parse_json_object(line, location)
                missing = sorted(set(COLUMNS) - row.keys())
                extra = sorted(row.keys() - set(COLUMNS))
                if missing or extra:
                    raise ValueError(f"{location}: unexpected JSONL schema (missing={missing}, extra={extra})")
                for field in COLUMNS:
                    if not isinstance(row[field], str):
                        raise ValueError(f"{location}: expected string for field {field!r}")
                index_row(rows, row, location)
        except UnicodeError as exc:
            raise ValueError(f"{path}: invalid UTF-8: {exc}") from exc
    return rows


def check_summary(path: Path, rows: dict[str, FaultRow]) -> str:
    try:
        summary = parse_json_object(path.read_text(encoding="utf-8"), str(path))
    except UnicodeError as exc:
        raise ValueError(f"{path}: invalid UTF-8: {exc}") from exc

    as_of = summary.get("as_of")
    try:
        valid_date = isinstance(as_of, str) and date.fromisoformat(as_of).isoformat() == as_of
    except ValueError:
        valid_date = False
    if not valid_date:
        raise ValueError(f"{path}: expected an as_of date in YYYY-MM-DD format, got {as_of!r}")
    for fault_id, row in rows.items():
        if row["as_of"] != as_of:
            raise ValueError(
                f"{path}: as_of {as_of!r} differs from fault ID {fault_id!r} "
                f"in both exports ({row['as_of']!r})"
            )

    total = summary.get("total_faults")
    if type(total) is not int or total != len(rows):
        raise ValueError(f"{path}: total_faults expected {len(rows)}, got {total!r}")
    for field in GROUP_FIELDS:
        key = f"fault_counts_by_{field}"
        reported = summary.get(key)
        if not isinstance(reported, dict) or any(type(count) is not int for count in reported.values()):
            raise ValueError(f"{path}: {key} must map labels to integer counts")
        expected = dict(Counter(row[field] for row in rows.values()))
        if reported != expected:
            raise ValueError(f"{path}: {key} mismatch (expected {expected!r}, got {reported!r})")
    return as_of


def check_exports(export_dir: Path) -> tuple[int, str]:
    """Return the reconciled fault count and audit date, or raise on the first discrepancy."""
    csv_rows = read_csv_rows(export_dir / "faults.csv")
    jsonl_rows = read_jsonl_rows(export_dir / "faults.jsonl")
    if csv_rows.keys() != jsonl_rows.keys():
        missing_csv = sorted(jsonl_rows.keys() - csv_rows.keys())
        missing_jsonl = sorted(csv_rows.keys() - jsonl_rows.keys())
        raise ValueError(
            f"{export_dir}: fault IDs missing from faults.csv: {missing_csv}; "
            f"missing from faults.jsonl: {missing_jsonl}"
        )
    for fault_id, csv_row in csv_rows.items():
        mismatches = [field for field in COLUMNS if csv_row[field] != jsonl_rows[fault_id][field]]
        if mismatches:
            raise ValueError(
                f"{export_dir}: faults.csv and faults.jsonl disagree for fault ID "
                f"{fault_id!r} in fields {', '.join(mismatches)}"
            )

    as_of = check_summary(export_dir / "summary.json", jsonl_rows)
    return len(jsonl_rows), as_of


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--export-dir",
        type=Path,
        default=DEFAULT_EXPORT_DIR,
        help="directory containing faults.csv, faults.jsonl, and summary.json (default: results/national_310)",
    )
    args = parser.parse_args(argv)
    try:
        count, as_of = check_exports(args.export_dir)
    except (OSError, ValueError) as exc:
        print(f"Export check failed: {exc}", file=sys.stderr)
        return 1
    print(f"National 310 exports agree on {count} fault records as of {as_of}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
