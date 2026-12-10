#!/usr/bin/env python3
"""Fetch verbatim authoritative PRC statutory texts into corpus/ and write corpus/manifest.json.

Sources:
- Direct public notices of the Supreme People’s Court and official government reprints.
- LawRefBook/Laws (verbatim mirror of 国家法律法规数据库 flk.npc.gov.cn)
- Cross-mapped to lexifina/china-law paths for future global-law integration.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import subprocess
import urllib.parse
import urllib.request
from dataclasses import asdict, dataclass
from typing import List

from civil_sources import civil_specs
from court_sources import OfficialSource, extract_official_text, fetch_official_text


ROOT = pathlib.Path(__file__).resolve().parent.parent
CORPUS_DIR = ROOT / "corpus"

RAW_BASE = "https://raw.githubusercontent.com/LawRefBook/Laws/master/"


@dataclass(frozen=True)
class ParagraphRepeal:
    article: int
    paragraph: int
    effective_date: str
    authority_id: str
    authority_article: int


@dataclass(frozen=True)
class CorpusSpec:
    id: str
    local_file: str
    lawrefbook_path: str
    china_law_path: str
    title_zh: str
    title_en: str
    norm_level: str
    enacted_date: str
    amended_date: str
    effective_date: str
    expected_start_article: int
    parent_law_id: str | None = None
    official_source: OfficialSource | None = None
    document_number: str | None = None
    corpus_format: str = "single_md"
    repealed_paragraphs: tuple[ParagraphRepeal, ...] = ()


SPECS: List[CorpusSpec] = [
    CorpusSpec(
        id="labor_contract_law",
        local_file="labor_contract_law.md",
        lawrefbook_path="社会法/劳动合同法(2012-12-28).md",
        china_law_path="法律/劳动合同法",
        title_zh="中华人民共和国劳动合同法",
        title_en="Labor Contract Law of the People's Republic of China",
        norm_level="nationalLaw",
        enacted_date="2007-06-29",
        amended_date="2012-12-28",
        effective_date="2013-07-01",
        expected_start_article=1,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="labor_contract_law_impl",
        local_file="labor_contract_law_impl.md",
        lawrefbook_path="行政法规/劳动合同法实施条例(2008-09-18).md",
        china_law_path="行政法规/中华人民共和国劳动合同法实施条例",
        title_zh="中华人民共和国劳动合同法实施条例",
        title_en="Implementing Regulations for the Labor Contract Law of the PRC",
        norm_level="adminRegulation",
        enacted_date="2008-09-18",
        amended_date="2008-09-18",
        effective_date="2008-09-18",
        expected_start_article=1,
        parent_law_id="labor_contract_law",
    ),
    CorpusSpec(
        id="income_tax_law",
        local_file="income_tax_law.md",
        lawrefbook_path="经济法/个人所得税法(2018-08-31).md",
        china_law_path="法律/个人所得税法",
        title_zh="中华人民共和国个人所得税法",
        title_en="Individual Income Tax Law of the People's Republic of China",
        norm_level="nationalLaw",
        enacted_date="1980-09-10",
        amended_date="2018-08-31",
        effective_date="2019-01-01",
        expected_start_article=1,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="income_tax_impl",
        local_file="income_tax_impl.md",
        lawrefbook_path="行政法规/个人所得税法实施条例(2018-12-18).md",
        china_law_path="行政法规/中华人民共和国个人所得税法实施条例",
        title_zh="中华人民共和国个人所得税法实施条例",
        title_en="Implementing Regulations for the Individual Income Tax Law of the PRC",
        norm_level="adminRegulation",
        enacted_date="1994-01-28",
        amended_date="2018-12-18",
        effective_date="2019-01-01",
        expected_start_article=1,
        parent_law_id="income_tax_law",
    ),
    CorpusSpec(
        id="civil_code_property",
        local_file="civil_code_property.md",
        lawrefbook_path="民法典/物权编.md",
        china_law_path="法律/民法典",
        title_zh="中华人民共和国民法典（第二编 物权）",
        title_en="Civil Code of the PRC (Book II: Real Rights)",
        norm_level="nationalLaw",
        enacted_date="2020-05-28",
        amended_date="2020-05-28",
        effective_date="2021-01-01",
        expected_start_article=205,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="civil_code_contracts",
        local_file="civil_code_contracts.md",
        lawrefbook_path="民法典/合同编.md",
        china_law_path="法律/民法典",
        title_zh="中华人民共和国民法典（第三编 合同）",
        title_en="Civil Code of the PRC (Book III: Contracts)",
        norm_level="nationalLaw",
        enacted_date="2020-05-28",
        amended_date="2020-05-28",
        effective_date="2021-01-01",
        expected_start_article=463,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="civil_code_personality",
        local_file="civil_code_personality.md",
        lawrefbook_path="民法典/人格权编.md",
        china_law_path="法律/民法典",
        title_zh="中华人民共和国民法典（第四编 人格权）",
        title_en="Civil Code of the PRC (Book IV: Personality Rights)",
        norm_level="nationalLaw",
        enacted_date="2020-05-28",
        amended_date="2020-05-28",
        effective_date="2021-01-01",
        expected_start_article=989,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="civil_code_family",
        local_file="civil_code_family.md",
        lawrefbook_path="民法典/婚姻家庭编.md",
        china_law_path="法律/民法典",
        title_zh="中华人民共和国民法典（第五编 婚姻家庭）",
        title_en="Civil Code of the PRC (Book V: Marriage and Family)",
        norm_level="nationalLaw",
        enacted_date="2020-05-28",
        amended_date="2020-05-28",
        effective_date="2021-01-01",
        expected_start_article=1040,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="civil_code_succession",
        local_file="civil_code_succession.md",
        lawrefbook_path="民法典/继承编.md",
        china_law_path="法律/民法典",
        title_zh="中华人民共和国民法典（第六编 继承）",
        title_en="Civil Code of the PRC (Book VI: Succession)",
        norm_level="nationalLaw",
        enacted_date="2020-05-28",
        amended_date="2020-05-28",
        effective_date="2021-01-01",
        expected_start_article=1119,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="civil_code_tort",
        local_file="civil_code_tort.md",
        lawrefbook_path="民法典/侵权责任编.md",
        china_law_path="法律/民法典",
        title_zh="中华人民共和国民法典（第七编 侵权责任）",
        title_en="Civil Code of the PRC (Book VII: Tort Liability)",
        norm_level="nationalLaw",
        enacted_date="2020-05-28",
        amended_date="2020-05-28",
        effective_date="2021-01-01",
        expected_start_article=1164,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="civil_code_succession_interp1",
        local_file="civil_code_succession_interp1.md",
        lawrefbook_path="司法解释/最高人民法院关于适用《民法典》继承编的解释（一）(2020-12-29).md",
        china_law_path="司法解释/最高人民法院关于适用《中华人民共和国民法典》继承编的解释（一）",
        title_zh="最高人民法院关于适用《中华人民共和国民法典》继承编的解释（一）",
        title_en="Supreme People's Court Interpretation (I) on Book VI (Succession) of the Civil Code",
        norm_level="judicialInterpretation",
        enacted_date="2020-12-29",
        amended_date="2020-12-29",
        effective_date="2021-01-01",
        expected_start_article=1,
        parent_law_id="civil_code_succession",
    ),
    CorpusSpec(
        id="enterprise_bankruptcy_law",
        local_file="enterprise_bankruptcy_law.md",
        lawrefbook_path="民法商法/企业破产法(2006-08-27).md",
        china_law_path="法律/企业破产法",
        title_zh="中华人民共和国企业破产法",
        title_en="Enterprise Bankruptcy Law of the People's Republic of China",
        norm_level="nationalLaw",
        enacted_date="2006-08-27",
        amended_date="2006-08-27",
        effective_date="2007-06-01",
        expected_start_article=1,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="company_law",
        local_file="company_law.md",
        lawrefbook_path="民法商法/公司法(2023-12-29).md",
        china_law_path="法律/公司法",
        title_zh="中华人民共和国公司法",
        title_en="Company Law of the People's Republic of China",
        norm_level="nationalLaw",
        enacted_date="1993-12-29",
        amended_date="2023-12-29",
        effective_date="2024-07-01",
        expected_start_article=1,
        parent_law_id=None,
    ),
    CorpusSpec(
        id="labor_dispute_interp1",
        local_file="labor_dispute_interp1.md",
        lawrefbook_path="司法解释/最高人民法院关于审理劳动争议案件适用法律问题的解释（一）(2020-12-29).md",
        china_law_path="司法解释/最高人民法院/最高人民法院关于审理劳动争议案件适用法律问题的解释（一）",
        title_zh="最高人民法院关于审理劳动争议案件适用法律问题的解释（一）",
        title_en="SPC Interpretation (I) on the Application of Law in Labor Disputes",
        norm_level="judicialInterpretation",
        enacted_date="2020-12-29",
        amended_date="2020-12-29",
        effective_date="2021-01-01",
        expected_start_article=1,
        parent_law_id="labor_contract_law",
        official_source=OfficialSource(
            url="https://www.court.gov.cn/zixun/xiangqing/282121.html",
            start_marker="为正确审理劳动争议案件，根据《中华人民共和国民法典》",
            end_marker="第五十四条",
            expected_text_sha256="41bfd84782086470e6039fbadb90bea38ec6092f234b9b625f7325e4c8cbf17e",
        ),
        document_number="法释〔2020〕26号",
        repealed_paragraphs=(ParagraphRepeal(32, 1, "2025-09-01", "labor_dispute_interp2", 21),),
    ),
    CorpusSpec(
        id="labor_dispute_interp2",
        local_file="labor_dispute_interp2.md",
        lawrefbook_path="司法解释/最高人民法院关于审理劳动争议案件适用法律问题的解释（二）(2025-07-31).md",
        china_law_path="司法解释/最高人民法院/最高人民法院关于审理劳动争议案件适用法律问题的解释（二）",
        title_zh="最高人民法院关于审理劳动争议案件适用法律问题的解释（二）",
        title_en="SPC Interpretation (II) on the Application of Law in Labor Disputes",
        norm_level="judicialInterpretation",
        enacted_date="2025-07-31",
        amended_date="2025-07-31",
        effective_date="2025-09-01",
        expected_start_article=1,
        parent_law_id="labor_contract_law",
        official_source=OfficialSource(
            url="https://www.court.gov.cn/fabu/xiangqing/472691.html",
            start_marker="为正确审理劳动争议案件，根据《中华人民共和国民法典》",
            end_marker="第二十一条",
            expected_text_sha256="20cf7bf6a1c15293cd2fdb5409e48af9f08edbaac7eaefdd33b802ee6e16fa9e",
        ),
        document_number="法释〔2025〕12号",
    ),
    CorpusSpec(
        id="public_institution_service_reply",
        local_file="public_institution_service_reply.md",
        lawrefbook_path="",
        china_law_path="司法解释/最高人民法院/最高人民法院关于事业单位工作人员脱产参加全日制学历教育后违反服务期约定有关问题的批复",
        title_zh="最高人民法院关于事业单位工作人员脱产参加全日制学历教育后违反服务期约定有关问题的批复",
        title_en="SPC Reply on Public Institution Staff Breaching Full-time Study Service Period Agreements",
        norm_level="judicialInterpretation",
        enacted_date="2026-07-29",
        amended_date="2026-07-29",
        effective_date="2026-07-30",
        expected_start_article=0,
        official_source=OfficialSource(
            url="https://www.court.gov.cn/fabu/xiangqing/507301.html",
            start_marker="宁夏回族自治区高级人民法院：",
            end_marker="二、",
            mark_headings=False,
            expected_text_sha256="5dd9a3bf513db104a06237857d249990fdf184a1809615b6e9dd46893ad71718",
        ),
        document_number="法释〔2026〕14号",
        corpus_format="unnumbered_reply",
    ),
    CorpusSpec(
        id="trade_union_law_interp",
        local_file="trade_union_law_interp.md",
        lawrefbook_path="司法解释/最高人民法院关于在民事审判工作中适用《工会法》若干问题的解释(2020-12-29).md",
        china_law_path="司法解释/最高人民法院/最高人民法院关于在民事审判工作中适用《中华人民共和国工会法》若干问题的解释",
        title_zh="最高人民法院关于在民事审判工作中适用《中华人民共和国工会法》若干问题的解释",
        title_en="SPC Interpretation on the Application of the Trade Union Law in Civil Trials (2020 Revision)",
        norm_level="judicialInterpretation",
        enacted_date="2003-06-25",
        amended_date="2020-12-29",
        effective_date="2021-01-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.court.gov.cn/zixun/xiangqing/282621.html",
            start_marker="为正确审理涉及工会经费和财产、工会工作人员权利的民事案件",
            end_marker="第八条工会组织就工会经费的拨缴",
            expected_text_sha256="0c5e1fbecc8f662e4f1fe0ea04f822b30ac0755846226b585fcb6ad59cb2c035",
        ),
        document_number="法释〔2003〕11号（法释〔2020〕17号修正并重新公布）",
    ),
    CorpusSpec(
        id="work_injury_admin_interp",
        local_file="work_injury_admin_interp.md",
        lawrefbook_path="司法解释/最高人民法院关于审理工伤保险行政案件若干问题的规定(2014-06-18).md",
        china_law_path="司法解释/最高人民法院/最高人民法院关于审理工伤保险行政案件若干问题的规定",
        title_zh="最高人民法院关于审理工伤保险行政案件若干问题的规定",
        title_en="SPC Provisions on Administrative Cases Concerning Work Injury Insurance",
        norm_level="judicialInterpretation",
        enacted_date="2014-06-18",
        amended_date="2014-06-18",
        effective_date="2014-09-01",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://www.court.gov.cn/fabu/xiangqing/6775.html",
            start_marker="为正确审理工伤保险行政案件",
            end_marker="第十条",
            expected_text_sha256="56ecece2523be736ab0805d0d888837b6cc0fe1e8b967be733256372df3f2798",
        ),
        document_number="法释〔2014〕9号",
    ),
    CorpusSpec(
        id="public_institution_personnel_interp",
        local_file="public_institution_personnel_interp.md",
        lawrefbook_path="司法解释/最高人民法院关于人民法院审理事业单位人事争议案件若干问题的规定(2003-08-27).md",
        china_law_path="司法解释/最高人民法院/最高人民法院关于人民法院审理事业单位人事争议案件若干问题的规定",
        title_zh="最高人民法院关于人民法院审理事业单位人事争议案件若干问题的规定",
        title_en="SPC Provisions on Personnel Disputes Involving Public Institutions",
        norm_level="judicialInterpretation",
        enacted_date="2003-08-27",
        amended_date="2003-08-27",
        effective_date="2003-09-05",
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://hrss.jl.gov.cn/ldgx/tjzc/201608/t20160823_2400001.html",
            start_marker="为了正确审理事业单位与其工作人员之间的人事争议案件",
            end_marker="第三条",
            expected_text_sha256="0a7c073d95839e9de6b9e9414e44ca57799cf5f2baf9ecd7fb4911265a9dce41",
        ),
        document_number="法释〔2003〕13号",
    ),
]


SPECS.extend(civil_specs(CorpusSpec))
SPECS.append(
    CorpusSpec(
        id="criminal_law_general",
        local_file="criminal_law_general.md",
        lawrefbook_path="",
        china_law_path="法律/刑法",
        title_zh="中华人民共和国刑法（第一编 总则）",
        title_en="Criminal Law of the PRC (Part I: General Provisions)",
        norm_level="nationalLaw",
        enacted_date="1979-07-01",
        amended_date="2023-12-29",
        effective_date="2024-03-01",  # 本版本中《刑法修正案（十二）》的施行日期。
        expected_start_article=1,
        official_source=OfficialSource(
            url="https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html",
            body_selector="class:arc_cont",
            start_marker="第一编 总则",
            start_occurrence=2,  # 第一次出现的位置在目录中。
            end_marker="第一百零一条 本法总则适用于",
            expected_text_sha256="cb5b2720039462e62294ed5846d63811eb29097f3746fdd80401ff7432941233",
        ),
    )
)

def fetch_raw_text(lawrefbook_path: str) -> tuple[str, str]:
    encoded = urllib.parse.quote(lawrefbook_path, safe="/")
    raw_url = RAW_BASE + encoded
    try:
        req = urllib.request.Request(raw_url, headers={"User-Agent": "lean-cn-law/0.1"})
        with urllib.request.urlopen(req, timeout=30) as resp:
            data = resp.read().decode("utf-8")
        return data, raw_url
    except Exception:
        api_path = f"repos/LawRefBook/Laws/contents/{encoded}"
        blob_url = f"https://github.com/LawRefBook/Laws/blob/master/{encoded}"
        try:
            # raw.githubusercontent.com is unreachable on some networks; the REST API serves the same
            # bytes, so the canonical raw URL is still recorded as the source.
            req = urllib.request.Request(
                f"https://api.github.com/{api_path}",
                headers={"User-Agent": "lean-cn-law/0.1", "Accept": "application/vnd.github.raw"},
            )
            with urllib.request.urlopen(req, timeout=30) as resp:
                return resp.read().decode("utf-8"), raw_url
        except Exception:
            out = subprocess.check_output(
                ["gh", "api", "-H", "Accept: application/vnd.github.raw", api_path],
                timeout=30,
            )
            return out.decode("utf-8"), blob_url


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", nargs="+", choices=[s.id for s in SPECS],
                        help="Refresh these entries, verifying SHA-256 of all other entries.")
    parser.add_argument("--official-html-dir", type=pathlib.Path,
                        help="Read <corpus-id>.html official snapshots instead of refetching HTML.")
    args = parser.parse_args()
    selected = args.only
    manifest_path = CORPUS_DIR / "manifest.json"
    previous = {}
    if selected:
        previous = {c["id"]: c for c in json.loads(
            manifest_path.read_text(encoding="utf-8")
        )["corpora"]}
    CORPUS_DIR.mkdir(parents=True, exist_ok=True)
    entries = []
    pending: list[tuple[pathlib.Path, bytes]] = []
    for spec in SPECS:
        if selected and spec.id not in selected:
            if spec.id not in previous:
                raise ValueError(f"Unfetched corpus entry {spec.id}: include it in --only")
            entry = previous[spec.id]
            if hashlib.sha256((ROOT / entry["local_file"]).read_bytes()).hexdigest() != entry["sha256"]:
                raise ValueError(f"Existing corpus SHA-256 mismatch: {spec.id}")
            entries.append(entry)
            continue
        if spec.official_source:
            if args.official_html_dir:
                snapshot = args.official_html_dir / f"{spec.id}.html"
                if not spec.official_source.expected_text_sha256:
                    raise ValueError(f"Offline source must be pinned: {spec.id}")
                body = extract_official_text(
                    spec.official_source, snapshot.read_text(encoding="utf-8-sig"),
                )
            else:
                body = fetch_official_text(spec.official_source)
            source_url = spec.official_source.url
            text = (
                f"# {spec.title_zh}\n\n"
                f"来源：{source_url}\n\n"
                f"文号：{spec.document_number or '见官方原文'}；版本日期：{spec.amended_date}；"
                f"生效日期：{spec.effective_date}。\n\n"
                f"<!-- INFO END -->\n\n{body}"
            )
        else:
            text, source_url = fetch_raw_text(spec.lawrefbook_path)
        normalized = text.replace("\r\n", "\n").replace("\r", "\n")
        if not normalized.endswith("\n"):
            normalized += "\n"
        out_path = CORPUS_DIR / spec.local_file
        data = normalized.encode("utf-8")
        pending.append((out_path, data))
        sha256 = hashlib.sha256(data).hexdigest()
        entry = {
            "id": spec.id,
            "local_file": f"corpus/{spec.local_file}",
            "lawrefbook_path": spec.lawrefbook_path,
            "china_law_path": spec.china_law_path,
            "source_url": source_url,
            "title_zh": spec.title_zh,
            "title_en": spec.title_en,
            "norm_level": spec.norm_level,
            "enacted_date": spec.enacted_date,
            "amended_date": spec.amended_date,
            "effective_date": spec.effective_date,
            "expected_start_article": spec.expected_start_article,
            "parent_law_id": spec.parent_law_id,
            "sha256": sha256,
            "bytes": len(data),
            "lines": normalized.count("\n"),
        }
        if spec.document_number:
            entry["document_number"] = spec.document_number
        if spec.corpus_format != "single_md":
            entry["format"] = spec.corpus_format
        if spec.repealed_paragraphs:
            entry["repealed_paragraphs"] = [asdict(r) for r in spec.repealed_paragraphs]
        entries.append(entry)
        print(f"Fetched {spec.local_file}: {len(normalized.splitlines())} lines, sha256={sha256[:12]}...")

    manifest = {
        "schema_version": "0.1.0",
        "source_authority": "国家法律法规数据库 via LawRefBook/Laws；最高人民法院官方发布及政府转载（见各条 source_url）",
        "lexifina_alignment": "lexifina/china-law",
        "corpora": entries,
    }
    manifest_path = CORPUS_DIR / "manifest.json"
    manifest_bytes = (json.dumps(manifest, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
    for path, data in pending:
        path.write_bytes(data)
    manifest_path.write_bytes(manifest_bytes)
    print(f"Wrote {manifest_path}")


if __name__ == "__main__":
    main()
