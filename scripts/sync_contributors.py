#!/usr/bin/env python3
"""Synchronize the equal contributor wall across contributors.json and bilingual READMEs.

Collects commit, pull request and issue authors, plus authors of issue/PR
conversation comments and inline PR review comments. Excludes bots and
configured automated agent accounts, sorts the contributors
alphabetically by handle (case-insensitive), and updates:
  - site/assets/contributors.json
  - README.md (between <!-- contributors:start --> and <!-- contributors:end -->)
  - README_EN.md (between <!-- contributors:start --> and <!-- contributors:end -->)
"""

from __future__ import annotations

import argparse
import html
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "site" / "assets" / "contributors.json"
README_PATHS = (ROOT / "README.md", ROOT / "README_EN.md")

DEFAULT_REPO = "lean-cn-law/lean-cn-law"
DEFAULT_EXCLUDE = (
    "claude",
    "codex",
    "copilot",
    "dependabot",
    "github-actions",
    "renovate",
    "web-flow",
)
START_MARKER = "<!-- contributors:start -->"
END_MARKER = "<!-- contributors:end -->"
CELLS_PER_ROW = 5
LINK_NEXT_RE = re.compile(r'<([^>]+)>;\s*rel="next"')


def is_excluded_user(user: dict[str, Any] | None, exclude_set: set[str]) -> bool:
    if not isinstance(user, dict):
        return True
    login = str(user.get("login") or "").strip()
    if not login:
        return True
    user_type = str(user.get("type") or "").strip()
    lower = login.lower()
    if user_type == "Bot" or lower.endswith("[bot]"):
        return True
    if lower in exclude_set:
        return True
    return False


def normalize_contributor(user: dict[str, Any]) -> dict[str, Any]:
    login = str(user["login"]).strip()
    uid = user.get("id")
    avatar_url = str(user.get("avatar_url") or "").strip()
    if not avatar_url and uid is not None:
        avatar_url = f"https://avatars.githubusercontent.com/u/{uid}?v=4"
    html_url = str(user.get("html_url") or f"https://github.com/{login}").strip()
    record: dict[str, Any] = {
        "login": login,
        "avatar_url": avatar_url,
        "html_url": html_url,
    }
    if uid is not None:
        record["id"] = int(uid)
    return record


def merge_and_sort_contributors(
    users: list[dict[str, Any] | None],
    exclude: list[str] | set[str] | tuple[str, ...],
) -> list[dict[str, Any]]:
    exclude_set = {x.strip().lower() for x in exclude if str(x).strip()}
    by_lower: dict[str, dict[str, Any]] = {}
    for user in users:
        if is_excluded_user(user, exclude_set):
            continue
        assert isinstance(user, dict)
        rec = normalize_contributor(user)
        key = rec["login"].lower()
        existing = by_lower.get(key)
        if existing is None:
            by_lower[key] = rec
        else:
            # Prefer records that include numeric GitHub user id & explicit avatar_url
            if "id" not in existing and "id" in rec:
                by_lower[key] = rec
    return sorted(by_lower.values(), key=lambda c: (c["login"].lower(), c["login"]))


def render_avatar_url(base_url: str, size: int) -> str:
    sep = "&" if "?" in base_url else "?"
    return f"{base_url}{sep}s={size}"


def render_readme_table(
    contributors: list[dict[str, Any]],
    cells_per_row: int = CELLS_PER_ROW,
) -> str:
    if not contributors:
        return "<!-- no contributors found -->"
    lines = ["<table>"]
    for idx in range(0, len(contributors), cells_per_row):
        row = contributors[idx : idx + cells_per_row]
        lines.append("  <tr>")
        for c in row:
            login = c["login"]
            href = html.escape(c["html_url"], quote=True)
            img = html.escape(render_avatar_url(c["avatar_url"], 96), quote=True)
            alt = html.escape(login, quote=True)
            label = html.escape(f"@{login}")
            lines.append('    <td align="center" width="145">')
            lines.append(f'      <a href="{href}">')
            lines.append(
                f'        <img src="{img}" width="64" height="64" alt="{alt}" /><br />'
            )
            lines.append(f"        <sub><b>{label}</b></sub>")
            lines.append("      </a>")
            lines.append("    </td>")
        lines.append("  </tr>")
    lines.append("</table>")
    return "\n".join(lines)


def replace_marked_block(content: str, rendered_block: str) -> str:
    start_idx = content.find(START_MARKER)
    end_idx = content.find(END_MARKER)
    if start_idx == -1 or end_idx == -1 or end_idx < start_idx:
        raise ValueError(
            f"Missing or malformed {START_MARKER} ... {END_MARKER} markers"
        )
    before = content[: start_idx + len(START_MARKER)]
    after = content[end_idx:]
    return f"{before}\n{rendered_block}\n{after}"


def resolve_github_token() -> str | None:
    for env_key in ("GITHUB_TOKEN", "GH_TOKEN"):
        val = os.environ.get(env_key, "").strip()
        if val:
            return val
    try:
        out = subprocess.check_output(
            ["gh", "auth", "token"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=10,
        ).strip()
        return out or None
    except (OSError, subprocess.SubprocessError):
        return None


def fetch_paginated_api(url: str, token: str | None) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    next_url: str | None = url
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "lean-cn-law-sync-contributors",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"

    while next_url:
        req = urllib.request.Request(next_url, headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=30) as resp:
                raw = resp.read().decode("utf-8")
                link_header = resp.headers.get("Link", "")
        except urllib.error.HTTPError as exc:
            body = exc.read().decode("utf-8", errors="replace")
            raise RuntimeError(
                f"GitHub API request failed ({exc.code}) for {next_url}: {body}"
            ) from exc
        payload = json.loads(raw)
        if not isinstance(payload, list):
            raise RuntimeError(f"Expected JSON list from {next_url}")
        items.extend(payload)
        match = LINK_NEXT_RE.search(link_header)
        next_url = match.group(1) if match else None
    return items


def fetch_all_github_users(repo: str, token: str | None) -> list[dict[str, Any]]:
    api_base = f"https://api.github.com/repos/{repo}"
    collected: list[dict[str, Any]] = []

    # 1. Commit authors
    for item in fetch_paginated_api(f"{api_base}/contributors?per_page=100", token):
        collected.append(item)

    # The repository-wide issue comment feed includes PR conversation comments.
    # Inline code review comments have their own repository-wide feed.
    endpoints = (
        "pulls?state=all&per_page=100",
        "issues?state=all&per_page=100",
        "issues/comments?per_page=100",
        "pulls/comments?per_page=100",
    )
    for endpoint in endpoints:
        for record in fetch_paginated_api(f"{api_base}/{endpoint}", token):
            user = record.get("user")
            if isinstance(user, dict):
                collected.append(user)

    return collected


def load_config(path: Path) -> dict[str, Any]:
    if not path.exists():
        return {
            "repo": DEFAULT_REPO,
            "exclude": list(DEFAULT_EXCLUDE),
            "contributors": [],
        }
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"{path} must contain a JSON object")
    return data


def build_payload(
    repo: str,
    exclude: list[str],
    contributors: list[dict[str, Any]],
) -> dict[str, Any]:
    clean_exclude = sorted({x.strip().lower() for x in exclude if str(x).strip()})
    return {
        "repo": repo,
        "exclude": clean_exclude,
        "contributors": contributors,
    }


def write_lf(path: Path, text: str) -> bool:
    normalized = text.replace("\r\n", "\n")
    old = path.read_text(encoding="utf-8") if path.exists() else None
    if old == normalized:
        return False
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(normalized)
    return True


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Sync contributors.json and README contributor tables."
    )
    parser.add_argument(
        "--from-json",
        action="store_true",
        help="Offline mode: render README tables from existing site/assets/contributors.json.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Offline sync check: verify contributors.json and README tables match without writing.",
    )
    parser.add_argument(
        "--repo",
        default=None,
        help="Override GitHub owner/repo (defaults to repo in contributors.json).",
    )
    args = parser.parse_args(argv)

    cfg = load_config(DATA_PATH)
    repo = args.repo or str(cfg.get("repo") or DEFAULT_REPO)
    exclude = list(cfg.get("exclude") or DEFAULT_EXCLUDE)

    if args.from_json or args.check:
        raw_contributors = cfg.get("contributors")
        if not isinstance(raw_contributors, list):
            raise ValueError(f"{DATA_PATH} must contain a 'contributors' list")
        contributors = merge_and_sort_contributors(raw_contributors, exclude)
    else:
        token = resolve_github_token()
        raw_users = fetch_all_github_users(repo, token)
        contributors = merge_and_sort_contributors(raw_users, exclude)

    payload = build_payload(repo, exclude, contributors)
    expected_json = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    rendered_table = render_readme_table(contributors)

    if args.check:
        mismatches: list[str] = []
        actual_json = (
            DATA_PATH.read_text(encoding="utf-8").replace("\r\n", "\n")
            if DATA_PATH.exists()
            else ""
        )
        if actual_json != expected_json:
            mismatches.append(str(DATA_PATH.relative_to(ROOT)))
        for readme in README_PATHS:
            actual_md = readme.read_text(encoding="utf-8").replace("\r\n", "\n")
            expected_md = replace_marked_block(actual_md, rendered_table)
            if actual_md != expected_md:
                mismatches.append(str(readme.relative_to(ROOT)))
        if mismatches:
            print(
                "Contributor wall out of sync in: " + ", ".join(mismatches),
                file=sys.stderr,
            )
            return 1
        print(
            f"Contributor wall sync check passed ({len(contributors)} contributors)."
        )
        return 0

    changed_files: list[str] = []
    if write_lf(DATA_PATH, expected_json):
        changed_files.append(str(DATA_PATH.relative_to(ROOT)))
    for readme in README_PATHS:
        actual_md = readme.read_text(encoding="utf-8").replace("\r\n", "\n")
        updated_md = replace_marked_block(actual_md, rendered_table)
        if write_lf(readme, updated_md):
            changed_files.append(str(readme.relative_to(ROOT)))

    if changed_files:
        print(
            f"Synced {len(contributors)} contributors; updated: {', '.join(changed_files)}"
        )
    else:
        print(f"Contributors already up to date ({len(contributors)} contributors).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
