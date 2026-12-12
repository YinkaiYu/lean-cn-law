"""Replay only the registered-capital test across the 2012 amendment, in fen."""
from datetime import date, timedelta
import json
from pathlib import Path

from corpus_checksums import read_verified_corpus
from edition_history import validate_history
from parsers import parse_single_markdown

ROOT = Path(__file__).resolve().parents[1]
LAW = "labor_contract_law"
OLD = "labor_contract_law_2007"
EVENT = "labor_contract_law_2012_amendment"
SOURCE = "https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201307/t20130701_780700.html"
# Pin the reviewed versions, not just whatever files match a future manifest.
PINS = {
    OLD: ("18dc985add806fafb1735bc636b449324ce06e6082fe3cf093f426e6096c97d0",
          "2008-01-01", "注册资本不得少于五十万元", 50_000_000),
    LAW: ("cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428",
          "2013-07-01", "（一）注册资本不得少于人民币二百万元", 200_000_000),
}


def compare(root, manifest, events):
    event, = [e for e in events if e["event_id"] == EVENT
              or OLD in e["old_editions"] or LAW in e["new_editions"]]
    old, = [e for e in manifest["historical_editions"] if e["id"] == OLD]
    new, = [e for e in manifest["corpora"] if e["id"] == LAW]
    if (event["event_id"] != EVENT or event["kind"] != "amendment" or event["source_url"] != SOURCE
            or event["decided"] != "2012-12-28" or event["effective"] != new["effective_date"]
            or event["old_editions"] != [OLD] or event["new_editions"] != [LAW]
            or old["historical_edition_of"] != LAW or new.get("historical_edition_of")):
        raise ValueError("unverified amendment or edition identity")
    related = [change for change in event["changes"]
               if any(p[1] == 57 for p in change["from"] + change["to"])]
    if any(type(n) is not int for change in related for pos in change["from"] + change["to"]
           for n in pos[1:3]):
        raise ValueError("invalid provision numbers")
    if related != [{"from": [[OLD, 57, 0, []]], "to": [[LAW, 57, 0, []]]}]:
        raise ValueError("expected one whole-article link for Art. 57")

    texts = {}
    thresholds = {}
    for entry in (old, new):
        key = entry["id"]
        digest, start, clause, amount = PINS[key]
        if (entry["sha256"], entry["effective_date"]) != (digest, start):
            raise ValueError(f"unreviewed edition: {key}")
        name = entry["local_file"]
        data = read_verified_corpus(root, entry)[name]
        texts[key] = parse_single_markdown(key, root / name, name, source_bytes=data)
        article, = [a for a in texts[key] if a.article_no == 57]
        if clause not in article.full_text:
            raise ValueError(f"unverified capital requirement: {key}")
        thresholds[key] = amount
    validate_history([old, new], [old], texts, [event])

    cutover = date.fromisoformat(event["effective"])
    inputs = sorted({n + offset for n in thresholds.values() for offset in (-1, 0, 1)})
    rows = []
    for day in (cutover - timedelta(days=1), cutover):
        edition = OLD if day < cutover else LAW
        rows.append({"date": day.isoformat(), "edition": edition, "sha256": PINS[edition][0],
                     "minimum_fen": thresholds[edition],
                     "meets_minimum": [n >= thresholds[edition] for n in inputs]})
    return {"status": "compared", "event": EVENT, "source": SOURCE, "article": 57,
            "scope": "registered_capital_only", "inputs_fen": inputs, "rows": rows}


def replay(root=ROOT):
    corpus = root / "corpus"
    try:
        manifest = json.loads((corpus / "manifest.json").read_text(encoding="utf-8"))
        events = json.loads((corpus / "edition_events.json").read_text(encoding="utf-8"))
        return compare(root, manifest, events)
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError) as exc:
        return {"status": "insufficient", "reason": str(exc)}


if __name__ == "__main__":
    result = replay()
    print(json.dumps(result, indent=2, sort_keys=True))
    raise SystemExit(0 if result["status"] == "compared" else 1)
