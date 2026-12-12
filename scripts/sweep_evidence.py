"""Offline evidence verification and conservative grouping for the semantic sweep."""

from __future__ import annotations

import hashlib
import json
import re
from collections import Counter, defaultdict
from typing import TYPE_CHECKING, Any

from parsers import ArticleId, article_label, parse_article_identity

if TYPE_CHECKING:
    from national_batch_audit import StatuteRecord

ArticleKey = int | str
_BOUNDARY = r"[0-9]+(?:\.[0-9]+)?(?:%|元|日|天|年|月|人|票)?"
_BOUNDARY_TITLE = re.compile(rf"(.*?)恰好({_BOUNDARY})(?:落空|定义真空)")


def normalize_zh(text: str) -> str:
    """Whitespace-only normalization for strict verbatim quote verification."""
    return re.sub(r"[\s\u3000\u00a0\u200b]+", "", text or "")


def parse_number(value: Any) -> ArticleId | None:
    if isinstance(value, ArticleId):
        return value
    if type(value) is int:
        return ArticleId(value) if value > 0 else None
    if not isinstance(value, str):
        return None
    value = value.strip()
    numeric = re.fullmatch(r"([0-9]+)(?:_([0-9]+))?", value)
    if numeric:
        base, suffix = numeric.groups()
        value = f"第{base}条之{suffix}" if suffix else f"第{base}条"
    try:
        return parse_article_identity(value)
    except ValueError:
        return None


def article_sort_key(value: ArticleKey | None) -> tuple[int, int]:
    number = parse_number(value)
    return (number.base, number.suffix) if number else (0, 0)


def format_article(value: ArticleKey | None) -> str:
    number = parse_number(value)
    return article_label(number) if number else "全文"


def _article_key(number: ArticleId) -> ArticleKey:
    return str(number) if number.suffix else number.base


def statute_text(statute: StatuteRecord) -> tuple[dict[ArticleKey, str], str]:
    numbered = {}
    for key, article in statute.articles.items():
        number = parse_number(key)
        if number:
            numbered[_article_key(number)] = article.full_text
    if numbered:
        return numbered, ""
    decision = statute.articles.get(0)
    if decision is not None:
        return {}, decision.full_text
    raw = statute.raw_text_full or ""
    if raw.startswith("---\n"):
        _, _, raw = raw[4:].partition("\n---\n")
    return {}, raw


def _find_quote(
    quote: str, cited: set[ArticleKey], numbered: dict[ArticleKey, str], decision: str,
) -> tuple[ArticleKey | None, str | None]:
    if not numbered:
        return None, None if quote in decision else "dropped_quote_mismatch"

    matches = {key for key, text in numbered.items() if quote in text}
    if len(matches) > 1:
        # A unique, explicit citation can disambiguate identical wording across articles.
        matches = matches & cited or matches
    if len(matches) == 1:
        return matches.pop(), None
    return None, "dropped_ambiguous_quote" if matches else "dropped_quote_mismatch"


def _problem_text(text: str) -> str:
    return normalize_zh(text).replace("％", "%").rstrip("。！!")


def _same_boundary(left: tuple[str, str, str], right: tuple[str, str, str]) -> bool:
    """Recognize a bare boundary assertion and a specific rendition of the same assertion."""
    ltitle, lcase, lanalysis = left
    rtitle, rcase, ranalysis = right
    lmatch = _BOUNDARY_TITLE.fullmatch(ltitle)
    rmatch = _BOUNDARY_TITLE.fullmatch(rtitle)
    if not lmatch or not rmatch:
        return False
    lsubject, lboundary = lmatch.groups()
    rsubject, rboundary = rmatch.groups()
    if lboundary != rboundary or (lsubject and rsubject and lsubject != rsubject):
        return False
    # Only reconcile short restatements of a missing endpoint. A shared
    # percentage is never enough to reconcile substantive analyses or facts.
    boundary = re.escape(lboundary)
    gap = re.compile(rf"(?:漏掉|遗漏|未覆盖){boundary}|(?:{boundary})?(?:落空|定义真空|真空)")
    if not all(gap.fullmatch(reason) for reason in (lanalysis, ranalysis)):
        return False
    if lcase == rcase:
        return bool(lcase)
    if lcase != lboundary and rcase != rboundary:
        return False
    example = rcase if lcase == lboundary else lcase
    return bool(re.fullmatch(rf"[甲乙丙丁]*(?:各|均|各自)?(?:{re.escape(lsubject or rsubject)})?{boundary}", example))


def _stable_json(value: Any) -> str:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def _group_proposals(
    proposals: list[dict[str, Any]], category: str,
) -> list[list[dict[str, Any]]]:
    exact: dict[tuple[tuple[ArticleKey, ...], tuple[str, str, str]], list[dict[str, Any]]] = defaultdict(list)
    for evidence in sorted(proposals, key=lambda p: (p["track"], p["model"], _stable_json(p))):
        title = _problem_text(evidence["headline"])
        example = _problem_text(evidence["counterexample"])
        analysis = _problem_text(evidence["analysis"])
        key = (tuple(evidence["articles"]), (title, example, analysis))
        exact[key].append(evidence)
    if category != "threshold_gap_or_overlap":
        return list(exact.values())

    groups = list(exact)
    neighbors: list[list[int]] = [[] for _ in groups]
    for i, (articles, problem) in enumerate(groups):
        for j in range(i + 1, len(groups)):
            other_articles, other_problem = groups[j]
            if articles == other_articles and _same_boundary(problem, other_problem):
                neighbors[i].append(j)
                neighbors[j].append(i)

    result = []
    for i, adjacent in enumerate(neighbors):
        # Merge only a mutually unambiguous pair. A general headline may fit two
        # detailed problems, so connected components would overstate agreement.
        if len(adjacent) == 1 and neighbors[adjacent[0]] == [i]:
            j = adjacent[0]
            if i < j:
                result.append(exact[groups[i]] + exact[groups[j]])
        else:
            result.append(exact[groups[i]])
    return result


def verify_and_merge_candidates(
    track_results: list[dict[str, dict[str, Any]]],
    by_short: dict[str, StatuteRecord],
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Verify each quote against one article and preserve each verified proposal."""
    stats: Counter[str] = Counter()
    statute_texts: dict[str, tuple[dict[ArticleKey, str], str]] = {}
    anchors: dict[tuple[str, ArticleKey | None, str, str, str], list[dict[str, Any]]] = defaultdict(list)

    for res_map in track_results:
        for unit_id, rec in res_map.items():
            if rec.get("error"):
                stats["unit_errors"] += 1
                continue
            short = rec["short_title"]
            if short not in by_short:
                continue
            if short not in statute_texts:
                numbered, decision = statute_text(by_short[short])
                statute_texts[short] = ({key: normalize_zh(text) for key, text in numbered.items()},
                                        normalize_zh(decision))
            numbered, decision = statute_texts[short]
            for f in rec.get("findings", []):
                stats["raw_emitted"] += 1
                quote = str(f.get("quote") or "").strip()
                q_norm = normalize_zh(quote)
                if len(q_norm) < 8:
                    stats["dropped_short_or_empty_quote"] += 1
                    continue
                raw_arts = f.get("articles")
                if isinstance(raw_arts, (int, str)):
                    raw_arts = [raw_arts]
                if not isinstance(raw_arts, list):
                    raw_arts = []
                cited = {
                    _article_key(number)
                    for item in raw_arts
                    if (number := parse_number(item)) is not None
                } & numbered.keys()
                quote_article, error = _find_quote(q_norm, cited, numbered, decision)
                if error:
                    stats[error] += 1
                    continue
                stats["verified_verbatim"] += 1
                if quote_article is not None:
                    cited.add(quote_article)
                category = str(f.get("category") or "other").strip()
                taxonomy = str(f.get("taxonomy_guess") or "interpretiveGap").strip()
                anchors[short, quote_article, category, q_norm, taxonomy].append({
                    "unit_id": rec.get("unit_id", unit_id),
                    "track": rec["track"],
                    "model": rec["model"],
                    "articles": sorted(cited, key=article_sort_key),
                    "quote_article": quote_article,
                    "severity": str(f.get("severity") or "medium").lower(),
                    "headline": str(f.get("title") or "").strip(),
                    "quote": quote,
                    "counterexample": str(f.get("counterexample") or "").strip(),
                    "analysis": str(f.get("analysis") or "").strip(),
                    "taxonomy_guess": taxonomy,
                })

    candidates = []
    for (short, quote_article, category, q_norm, _), proposals in anchors.items():
        statute = by_short[short]
        for group in _group_proposals(proposals, category):
            evidence = sorted(group, key=lambda p: (p["track"], p["model"], _stable_json(p)))
            lead = evidence[0]
            sources = sorted({p["track"] for p in evidence})
            models = sorted({p["model"] for p in evidence})
            dual = (len(sources) >= 2 and len(models) >= 2
                    and bool(lead["headline"] and lead["counterexample"]))
            # Skeptic checkpoint entries belong to this evidence and cannot be reused
            # for a different finding with the same statute, article and category.
            identity = _stable_json([short, quote_article, category, q_norm, evidence])
            cid = hashlib.sha256(identity.encode("utf-8")).hexdigest()[:12]
            candidates.append({
                "id": cid,
                "department": statute.department,
                "title": statute.title,
                "short_title": short,
                "effective": statute.mirror_effective or statute.catalog_effective,
                "articles": lead["articles"],
                "primary_article": quote_article if quote_article is not None else 0,
                "quote_article": quote_article,
                "category": category,
                "severity": "high" if any(p["severity"] == "high" for p in evidence) else lead["severity"],
                "headline": lead["headline"],
                "quote": lead["quote"],
                "counterexample": lead["counterexample"],
                "analysis": lead["analysis"],
                "taxonomy_guess": lead["taxonomy_guess"],
                "sources": sources,
                "models": models,
                "evidence": evidence,
                "alt_proposals": evidence[1:],
                "dual_model_consensus": dual,
            })
    candidates.sort(key=lambda c: (not c["dual_model_consensus"], c["severity"] != "high",
                                   c["department"], c["short_title"], article_sort_key(c["primary_article"]),
                                   c["id"]))
    stats["unique_verified_candidates"] = len(candidates)
    stats["dual_model_consensus_count"] = sum(c["dual_model_consensus"] for c in candidates)
    return candidates, dict(stats)


def _quote_window(text: str, quote: str, limit: int) -> str:
    if len(text) <= limit or not quote:
        return text[:limit]
    # Translate the normalized offset back to raw text without altering displayed wording.
    q_norm = normalize_zh(quote)
    chars = list(re.finditer(r"[^\s\u3000\u00a0\u200b]", text))
    offset = "".join(m[0] for m in chars).find(q_norm)
    if offset < 0:
        return text[:limit]
    first = chars[offset].start()
    last = chars[offset + len(q_norm) - 1].end()
    start = min(max(0, first - max(0, limit - (last - first)) // 2), len(text) - limit)
    return text[start:start + limit]


def build_context(c: dict[str, Any], by_short: dict[str, StatuteRecord]) -> str:
    numbered, decision = statute_text(by_short[c["short_title"]])
    if not numbered:
        return _quote_window(decision, c["quote"], 12000)

    ordered = sorted(numbered, key=article_sort_key)
    quote_article = c.get("quote_article", c["primary_article"])
    cited = set(c["articles"])
    if quote_article in numbered:
        cited.add(quote_article)
    wanted = set(cited)
    for i, key in enumerate(ordered):
        if key in cited:
            wanted.update(ordered[max(0, i - 2):i + 3])

    # Give the matched article priority so the context limit cannot hide the evidence.
    limit = 16000
    excerpts = {}
    for key in sorted(wanted & numbered.keys(),
                      key=lambda key: (key != quote_article, key not in cited, article_sort_key(key))):
        label = f"【{format_article(key)}】"
        budget = limit - len(label) - bool(excerpts)
        if budget <= 0:
            break
        quote = c["quote"] if key == quote_article else ""
        excerpts[key] = label + _quote_window(numbered[key], quote, budget)
        limit -= len(excerpts[key]) + (len(excerpts) > 1)
    return "\n".join(excerpts[key] for key in ordered if key in excerpts)
