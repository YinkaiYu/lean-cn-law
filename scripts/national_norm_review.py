#!/usr/bin/env python3
"""把 #1012 的缺款 JSON 转为离线、尚未复核的逐款任务包。

用法：python scripts/national_norm_review.py gaps.json --mirror /path/to/china-law
可用 --index 和 --mirror-catalog 指定可信的同版索引/摘要（含人工测试夹具）。
工具不读取 Norm、不重新定位缺口、不抽取或补录规则，也不更新仓库生成物。
标准输出是稳定排序的 UTF-8 JSON；错误写入 stderr，退出码 2，不输出部分任务。

输入采用 #1012 的 pinned_mirror_commit/as_of_date/totals/gaps 格式。
unit_line 是条/正文单元起始行，不能当作款行号。复用主干解析器确定款及项；
paragraph_text 是解析器保留的正文，source_excerpt 保留对应物理行（首款可能
含条标题），context 保留完整源文件和全部兄弟款。出处链接固定到镜像提交，
不把镜像说成另行核实过的官方发布页，也不由日期推断个案适用。

decision 为 null，reason/reviewer/reviewed_at 为空。复核人应另存判定和理由；
位置缺口不是法学结论。输入总数只做契约与法源位置核对，不重新验证 Norm 覆盖。
输入摘要按排序后的清单及规范 JSON 计算，反序输入、键顺序和运行路径不影响输出。
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from datetime import date
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from urllib.parse import quote

from build_national_skeleton import parse_unnumbered_markdown
from parsers import ARTICLE_RE, HEADING_RE, article_parts, parse_china_law_dir
from statute_catalog import read_decision, read_instrument

ROOT = Path(__file__).resolve().parents[1]
TOTAL_FIELDS = (
    "statutes", "units", "empty_units", "paragraphs", "items", "norms",
    "whole_units", "whole_paragraphs", "partial_units", "partial_paragraphs",
    "missing_paragraphs",
)


class ReviewError(ValueError):
    """An explicit diagnostic; a failed check never yields a partial packet."""

    def __init__(self, code: str, message: str):
        super().__init__(f"[{code}] {message}")


def require(condition: bool, code: str, message: str) -> None:
    if not condition:
        raise ReviewError(code, message)


def object_fields(value, fields, label: str) -> dict:
    require(isinstance(value, dict), "invalid_input", f"{label}: expected object")
    missing = sorted(set(fields) - value.keys())
    require(not missing, "incomplete_input", f"{label}: missing fields {missing}")
    return value


def number(value, label: str, minimum: int = 0) -> int:
    require(type(value) is int and value >= minimum, "invalid_input",
            f"{label}: expected integer >= {minimum}, got {value!r}")
    return value


def string(value, label: str) -> str:
    require(isinstance(value, str) and bool(value.strip()), "invalid_input",
            f"{label}: expected nonempty string")
    return value


def iso_date(value, label: str) -> str:
    string(value, label)
    try:
        valid = date.fromisoformat(value).isoformat() == value
    except ValueError:
        valid = False
    require(valid, "invalid_input", f"{label}: expected YYYY-MM-DD")
    return value


def digest(value, label: str, length: int = 64) -> str:
    require(isinstance(value, str) and re.fullmatch(rf"[0-9a-f]{{{length}}}", value),
            "invalid_input", f"{label}: expected full lowercase {length}-digit digest")
    return value


def relative_path(value, label: str) -> str:
    string(value, label)
    path = PurePosixPath(value)
    require(bool(path.parts) and not path.is_absolute() and path.as_posix() == value
            and all(part not in {".", ".."} for part in path.parts)
            and not any(c in value for c in ("\\", "\x00", ":")),
            "invalid_input", f"{label}: expected canonical relative mirror path")
    return value


def read_json(path: Path) -> dict:
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate_input", f"{path.name}: duplicate JSON key {key!r}")
            result[key] = value
        return result

    def constant(value):
        raise ReviewError("invalid_input", f"{path.name}: non-JSON number {value}")

    try:
        return json.loads(path.read_bytes().decode("utf-8"), object_pairs_hook=pairs,
                          parse_constant=constant)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise ReviewError("invalid_json", f"{path.name}: malformed or truncated UTF-8 JSON: {error}") from error


def canonical_digest(value) -> str:
    return sha256(json.dumps(value, ensure_ascii=False, sort_keys=True,
                             separators=(",", ":"), allow_nan=False).encode("utf-8")).hexdigest()


def position(row: dict) -> tuple:
    return row["law_id"], row["article"], row["suffix"], row["paragraph"]


def validate_inputs(report: dict, index: dict, catalog: dict) -> tuple[list[dict], dict, dict]:
    object_fields(report, ("pinned_mirror_commit", "as_of_date", "totals", "gaps"), "gaps")
    object_fields(index, ("pinned_mirror_commit", "as_of_date", "statutes", "totals"), "index")
    object_fields(catalog, ("commit", "instruments"), "mirror catalog")
    pin = digest(index["pinned_mirror_commit"], "index.pinned_mirror_commit", 40)
    require(report["pinned_mirror_commit"] == pin == catalog["commit"], "version_mismatch",
            "gap list, index and mirror catalog must name the same full commit")
    require(iso_date(report["as_of_date"], "gaps.as_of_date") ==
            iso_date(index["as_of_date"], "index.as_of_date"), "version_mismatch", "as_of_date differs")
    require(isinstance(index["statutes"], list) and bool(index["statutes"]),
            "incomplete_input", "index.statutes: expected nonempty list")
    laws, paths = {}, set()
    fields = ("law_id", "title_zh", "short_title", "mirror_path", "sha256", "effective_date",
              "article_count", "paragraph_count", "is_unnumbered_body")
    for law in index["statutes"]:
        object_fields(law, fields, "index.statutes[]")
        law_id = string(law["law_id"], "law_id")
        path = relative_path(law["mirror_path"], f"{law_id}.mirror_path")
        require(law_id not in laws and path not in paths, "duplicate_input",
                f"duplicate/ambiguous statute identity: {law_id}, {path}")
        for key in ("title_zh", "short_title"):
            string(law[key], f"{law_id}.{key}")
        digest(law["sha256"], f"{law_id}.sha256")
        iso_date(law["effective_date"], f"{law_id}.effective_date")
        number(law["article_count"], f"{law_id}.article_count", 1)
        number(law["paragraph_count"], f"{law_id}.paragraph_count")
        require(type(law["is_unnumbered_body"]) is bool, "invalid_input", f"{law_id}: invalid body flag")
        laws[law_id] = law
        paths.add(path)
    require(isinstance(catalog["instruments"], list), "invalid_input", "catalog.instruments: expected list")
    sources = {}
    for source in catalog["instruments"]:
        object_fields(source, ("path", "title", "effective", "articles", "state", "sha256"), "catalog entry")
        path = relative_path(source["path"], "catalog.path")
        require(path not in sources, "duplicate_input", f"ambiguous catalog path: {path}")
        sources[path] = source

    totals = object_fields(report["totals"], TOTAL_FIELDS, "totals")
    for key in TOTAL_FIELDS:
        number(totals[key], f"totals.{key}")
    expected = {"statutes": len(laws), "units": sum(s["article_count"] for s in laws.values()),
                "paragraphs": sum(s["paragraph_count"] for s in laws.values())}
    index_totals = object_fields(index["totals"], ("live_statutes", "articles_and_bodies", "paragraphs"), "index.totals")
    for key, idx in (("statutes", "live_statutes"), ("units", "articles_and_bodies"), ("paragraphs", "paragraphs")):
        require(totals[key] == expected[key] == number(index_totals[idx], f"index.totals.{idx}"),
                "count_mismatch", f"{key}: list totals, index totals and statute counts differ")
    require(isinstance(report["gaps"], list), "invalid_input", "gaps: expected list")
    seen, groups = set(), defaultdict(list)
    fields = ("law_id", "title_zh", "section_id", "article", "suffix", "paragraph", "kind", "source", "unit_line")
    for row in report["gaps"]:
        object_fields(row, fields, "gaps[]")
        law_id = string(row["law_id"], "gap.law_id")
        require(law_id in laws, "position_mismatch", f"unknown law_id: {law_id}")
        law = laws[law_id]
        a = number(row["article"], f"{law_id}.article")
        s = number(row["suffix"], f"{law_id}.suffix")
        number(row["paragraph"], f"{law_id}.paragraph", 1)
        number(row["unit_line"], f"{law_id}.unit_line", 1)
        require(row["kind"] in ("whole", "partial"), "invalid_input", f"{law_id}: invalid kind")
        section = f"{law_id}#" + (f"art{a}" + (f"_{s}" if s else "") if a else "body")
        require(row["section_id"] == section and (a == 0) == law["is_unnumbered_body"] and (a > 0 or s == 0),
                "position_mismatch", f"{law_id}: mismatched section/article/suffix/body")
        require(row["title_zh"] == law["title_zh"], "version_mismatch", f"{section}: law title differs from index")
        source = relative_path(row["source"], f"{section}.source")
        require(source == law["mirror_path"] or source.startswith(law["mirror_path"] + "/"),
                "position_mismatch", f"{section}: source is outside the indexed instrument")
        key = position(row)
        require(key not in seen, "duplicate_input", f"duplicate gap position: {key}")
        seen.add(key)
        groups[key[:3]].append(row)
    counts = Counter(row["kind"] for row in report["gaps"])
    unit_counts = Counter()
    for group in groups.values():
        first = group[0]
        require(all(all(row[key] == first[key] for key in ("kind", "source", "unit_line")) for row in group),
                "ambiguous_input", f"{first['section_id']}: conflicting kind/source/unit_line")
        unit_counts[first["kind"]] += 1
    for kind in ("whole", "partial"):
        require(totals[kind + "_paragraphs"] == counts[kind] and totals[kind + "_units"] == unit_counts[kind],
                "count_mismatch", f"{kind}: declared counts do not match gap rows/units (possibly truncated)")
    require(totals["missing_paragraphs"] == len(seen) == totals["paragraphs"] - totals["items"],
            "count_mismatch", "missing_paragraphs/paragraphs/items disagree (possibly truncated)")
    require(totals["norms"] >= totals["items"] and
            totals["empty_units"] + sum(unit_counts.values()) <= totals["units"],
            "count_mismatch", "impossible Norm/item/unit totals")
    return sorted(report["gaps"], key=position), laws, sources


def checked_path(root: Path, relative: str) -> Path:
    path = root
    for part in PurePosixPath(relative).parts:
        path = path / part
        require(not path.is_symlink(), "source_missing", f"symbolic source path: {relative}")
    require(path.exists(), "source_missing", f"missing local source: {relative}")
    return path


def mirror_git(mirror: Path, *args: str) -> bytes:
    """Use only local Git objects, even for a partial/promisor checkout."""
    env = {**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1", "GIT_OPTIONAL_LOCKS": "0"}
    try:
        return subprocess.check_output(["git", "-C", str(mirror), *args], env=env, stderr=subprocess.PIPE)
    except (OSError, subprocess.CalledProcessError) as error:
        raise ReviewError("mirror_unavailable", f"cannot read local mirror Git metadata/blob: {error}") from error


def check_checkout(mirror: Path, pin: str, paths: list[str]) -> None:
    require(Path(mirror_git(mirror, "rev-parse", "--show-toplevel").decode().strip()).resolve() == mirror.resolve(),
            "version_mismatch", "--mirror must be the checkout root")
    actual = mirror_git(mirror, "rev-parse", "--verify", "HEAD").decode().strip()
    require(actual == pin, "version_mismatch", f"expected mirror {pin}, found {actual}")
    if paths:
        dirty = mirror_git(mirror, "-c", "core.quotepath=false", "status", "--porcelain", "--untracked-files=all", "--", *paths).decode()
        require(not dirty, "modified_source", f"local mirror sources changed: {dirty.strip()}")


def pinned_source_bytes(mirror: Path, pin: str, relative: str) -> bytes:
    """Bind the entire displayed context, including YAML, to the immutable commit.

    The existing decision digest omits YAML. Git status also honours index flags
    such as skip-worktree, so neither is sufficient to authenticate that context.
    """
    data = checked_path(mirror, relative).read_bytes()
    original = mirror_git(mirror, "cat-file", "blob", f"{pin}:{relative}")
    require(data == original, "source_digest_mismatch",
            f"{relative}: complete source bytes differ from the pinned Git blob (including metadata)")
    return data


def load_law(mirror: Path, law: dict, sources: dict) -> dict:
    path = law["mirror_path"]
    require(path in sources, "source_missing", f"no pinned catalog entry for {path}")
    expected = sources[path]
    require(expected["sha256"] == law["sha256"] and expected["state"] == "text",
            "version_mismatch", f"{path}: index and catalog fingerprints/state differ")
    target = checked_path(mirror, path)
    try:
        if target.is_file():
            actual = read_decision(mirror, target)
        else:
            files = sorted(target.iterdir())
            for entry in files:
                require(entry.is_file() and not entry.is_symlink(), "ambiguous_source", f"unsupported source member: {entry.name}")
            actual = read_instrument(mirror, target, files)
        require(actual == expected, "source_digest_mismatch", f"{path}: local source metadata/digest differs or is truncated")
        if law["is_unnumbered_body"]:
            body = target if target.is_file() else checked_path(mirror, f"{path}/全文.md")
            require(not target.is_dir() or not list(target.glob("第*条*.md")),
                    "ambiguous_source", f"{path}: both numbered and unnumbered bodies")
            articles = [parse_unnumbered_markdown(law["short_title"], body.relative_to(mirror).as_posix(), body.read_text(encoding="utf-8"))]
        else:
            require(target.is_dir(), "ambiguous_source", f"{path}: numbered statute must be a directory")
            articles = parse_china_law_dir(law["short_title"], target, rel_root=mirror)
    except (OSError, UnicodeError, ValueError) as error:
        if isinstance(error, ReviewError):
            raise
        raise ReviewError("ambiguous_source", f"{path}: {error}") from error
    mapped = {}
    for article in articles:
        key = article_parts(article.article_no)
        require(key not in mapped, "ambiguous_source", f"{path}: duplicate article {key}")
        require([p.para_no for p in article.paragraphs] == list(range(1, len(article.paragraphs) + 1)),
                "ambiguous_source", f"{path}: non-sequential paragraph positions")
        mapped[key] = article
    require(len(mapped) == law["article_count"] and sum(len(a.paragraphs) for a in articles) == law["paragraph_count"],
            "position_mismatch", f"{path}: parsed article/paragraph counts differ from index")
    return mapped


def paragraph_spans(article, raw: str) -> list[dict]:
    lines = raw.splitlines(keepends=True)
    rows = []
    previous = 0
    for i, para in enumerate(article.paragraphs):
        start = para.line_no
        stop = article.paragraphs[i + 1].line_no if i + 1 < len(article.paragraphs) else len(lines) + 1
        require(previous < start < stop <= len(lines) + 1 and article.line_no <= start,
                "position_mismatch", f"{article.source_file}: invalid paragraph line range")
        pieces = "\n".join([para.text, *para.items]).splitlines()
        require(bool(pieces), "source_missing", f"{article.source_file}:{start}: empty paragraph")
        cursor = start
        for offset, piece in enumerate(pieces):
            if offset:
                cursor += 1
                while cursor < stop and (not lines[cursor - 1].strip() or HEADING_RE.match(lines[cursor - 1].strip())):
                    cursor += 1
            require(cursor < stop, "source_missing", f"{article.source_file}:{start}: truncated paragraph")
            physical = lines[cursor - 1].strip()
            if cursor == article.line_no and article.article_no != 0:
                heading = ARTICLE_RE.match(physical.lstrip("#").strip())
                require(heading is not None, "position_mismatch", f"{article.source_file}:{cursor}: article heading missing")
                physical = (heading["body"] or "").strip()
            require(physical == piece, "ambiguous_source", f"{article.source_file}:{cursor}: parser text cannot be located exactly")
        rows.append({"paragraph": para.para_no, "start_line": start, "end_line": cursor,
                     "text": "\n".join([para.text, *para.items]),
                     "source_excerpt": "".join(lines[start - 1:cursor])})
        previous = cursor
    return rows


def build_packet(report: dict, index: dict, catalog: dict, mirror: Path) -> dict:
    gaps, laws, sources = validate_inputs(report, index, catalog)
    mirror = mirror.resolve()
    selected = sorted({row["law_id"] for row in gaps})
    paths = sorted(laws[law_id]["mirror_path"] for law_id in selected)
    check_checkout(mirror, index["pinned_mirror_commit"], paths)
    parsed = {law_id: load_law(mirror, laws[law_id], sources) for law_id in selected}
    grouped = defaultdict(list)
    for row in gaps:
        grouped[position(row)[:3]].append(row)
    contexts = {}
    for (law_id, a, s), group in grouped.items():
        require((a, s) in parsed[law_id], "position_mismatch", f"{group[0]['section_id']}: article not found")
        article = parsed[law_id][(a, s)]
        requested = {row["paragraph"] for row in group}
        available = {p.para_no for p in article.paragraphs}
        require(requested <= available, "position_mismatch", f"{group[0]['section_id']}: paragraph not found")
        require((requested == available) == (group[0]["kind"] == "whole"), "kind_mismatch",
                f"{group[0]['section_id']}: whole must list every paragraph; partial must leave a covered sibling")
        require(article.source_file == group[0]["source"] and article.line_no == group[0]["unit_line"],
                "position_mismatch", f"{group[0]['section_id']}: source/unit_line differs from parsed source")
        data = pinned_source_bytes(mirror, index["pinned_mirror_commit"], article.source_file)
        raw = data.decode("utf-8")
        contexts[(law_id, a, s)] = (sha256(data).hexdigest(), raw, paragraph_spans(article, raw))
    tasks = []
    for row in gaps:
        law = laws[row["law_id"]]
        file_digest, raw, spans = contexts[position(row)[:3]]
        span = next(p for p in spans if p["paragraph"] == row["paragraph"])
        url = (f"https://github.com/lexifina/china-law/blob/{index['pinned_mirror_commit']}/"
               f"{quote(row['source'], safe='/')}#L{span['start_line']}-L{span['end_line']}")
        tasks.append({
            "task_id": f"{row['section_id']}/p{row['paragraph']}",
            **{key: row[key] for key in ("law_id", "title_zh", "section_id", "article", "suffix", "paragraph", "kind")},
            "source": {"file": row["source"], "unit_line": row["unit_line"],
                       "start_line": span["start_line"], "end_line": span["end_line"],
                       "mirror_url": url, "instrument_sha256": law["sha256"], "file_sha256": file_digest,
                       "effective_date": law["effective_date"]},
            "paragraph_text": span["text"], "source_excerpt": span["source_excerpt"],
            "context": {"source_text": raw, "paragraphs": spans},
            "review": {"status": "unreviewed", "decision": None, "reason": "", "reviewer": "", "reviewed_at": ""},
        })
    # Check again after parsing so an ordinary concurrent edit does not produce a packet.
    check_checkout(mirror, index["pinned_mirror_commit"], paths)
    normalized = {"pinned_mirror_commit": report["pinned_mirror_commit"], "as_of_date": report["as_of_date"],
                  "totals": {key: report["totals"][key] for key in TOTAL_FIELDS}, "gaps": gaps}
    return {"schema_version": 1, "pinned_mirror_commit": report["pinned_mirror_commit"],
            "as_of_date": report["as_of_date"], "input_sha256": canonical_digest(normalized),
            "input_totals": normalized["totals"], "task_count": len(tasks),
            "notice_zh": "仅为逐款复核准备；decision 与理由留空，不推定应补录或已复核。",
            "notice_en": "Review preparation only; no extraction decision or completed review is inferred.",
            "tasks": tasks}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("gaps", type=Path, help="#1012 已生成的清单 JSON")
    parser.add_argument("--mirror", type=Path, required=True, help="固定提交的本地 china-law 检出；不联网")
    parser.add_argument("--index", type=Path, default=ROOT / "reports/national_300_skeleton_index.json")
    parser.add_argument("--mirror-catalog", type=Path, default=ROOT / "corpus/catalog/mirror_8cfb75c.json")
    args = parser.parse_args(argv)
    try:
        packet = build_packet(read_json(args.gaps), read_json(args.index), read_json(args.mirror_catalog), args.mirror)
        output = (json.dumps(packet, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode("utf-8")
    except (OSError, UnicodeError, ValueError) as error:
        print(f"national_norm_review: {error}", file=sys.stderr)
        return 2
    sys.stdout.buffer.write(output)
    return 0


if __name__ == "__main__":
    sys.exit(main())
