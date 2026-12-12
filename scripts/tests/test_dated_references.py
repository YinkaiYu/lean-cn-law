from pathlib import Path
import sys
from types import SimpleNamespace as S
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from dated_references import collect_repeal_rows, day_key, render_dated_references
from parsers import ArticleId


class DatedReferencesTest(unittest.TestCase):
    def setUp(self):
        self.c=[{'id':'older','effective_date':'2020-02-29'},
                {'id':'newer','effective_date':'2025-09-01'}]
        self.s={'older':{32:S(paragraphs=[S(para_no=1),S(para_no=2)])},
                'newer':{21:S(paragraphs=[S(para_no=1),S(para_no=2)])}}
        self.r=[dict(law_id='older',article=32,paragraph=1,authority_id='newer',
                     authority_article=21,effective_date='2025-09-01')]
        self.edges=[S(target_law_id='older',target_article=32,target_para=1,
                      source_law_id='newer',source_article=21,source_para=1)]

    def output(self, edges=None):
        return render_dated_references(self.c,self.s,self.r,self.edges if edges is None else edges)

    def test_boundary_sibling_and_authority(self):
        got=self.output()
        self.assertIn('⟨⟨"older", 32, 0, 1⟩, 20200229, some 20250901⟩',got)
        self.assertIn('⟨⟨"older", 32, 0, 2⟩, 20200229, none⟩',got)
        self.assertIn('⟨⟨"newer", 21, 0, 1⟩, ⟨"older", 32, 0, 1⟩, 20250901⟩',got)
        self.assertEqual(day_key('2020-02-29'),20200229)

    def test_ambiguous_or_missing_text_ref_uses_article_root(self):
        target='⟨⟨"newer", 21, 0, 0⟩, ⟨"older", 32, 0, 1⟩, 20250901⟩'
        self.assertIn(target,self.output([]))
        second=S(**(vars(self.edges[0])|{'source_para':2}))
        self.assertIn(target,self.output([self.edges[0],second]))
        self.assertEqual(self.output([self.edges[0],second]),self.output([second,self.edges[0]]))

    def test_bad_date_rejected(self):
        for v in ('2025-02-29','20250901','2025-9-1'):
            with self.subTest(v=v),self.assertRaises(ValueError):day_key(v)
        for bad in ('2020-02-29', '2025-08-31'):
            with self.subTest(effective_date=bad):
                self.r[0]['effective_date']=bad
                with self.assertRaisesRegex(ValueError,'Invalid commencement'):self.output()

    def test_duplicate_repeal_rejected(self):
        self.r.append(dict(self.r[0]))
        with self.assertRaisesRegex(ValueError,'Duplicate repeal'):self.output()

    def test_missing_target_paragraph_rejected(self):
        self.r[0]['paragraph']=99
        with self.assertRaisesRegex(ValueError,'Missing target paragraph'):self.output()

    def test_inserted_article_id_sorts_and_renders_with_integer_articles(self):
        inserted = ArticleId(17, 1)
        self.s['older'][17] = S(paragraphs=[S(para_no=1)])
        self.s['older'][inserted] = S(paragraphs=[S(para_no=1), S(para_no=2)])
        self.r = [
            dict(law_id='older', article=inserted, paragraph=1, authority_id='newer',
                 authority_article=21, effective_date='2025-09-01'),
            dict(law_id='older', article=17, paragraph=1, authority_id='newer',
                 authority_article=21, effective_date='2025-09-01'),
        ]
        got = self.output([])
        self.assertIn('⟨⟨"older", 17, 0, 1⟩, 20200229, some 20250901⟩', got)
        self.assertIn('⟨⟨"older", 17, 1, 1⟩, 20200229, some 20250901⟩', got)
        self.assertIn('⟨⟨"older", 17, 1, 2⟩, 20200229, none⟩', got)
        self.assertLess(
            got.index('⟨"older", 17, 0, 1⟩'),
            got.index('⟨"older", 17, 1, 1⟩'),
        )

    def test_provision_windows_cover_corpora_historical_editions_and_partial_repeals(self):
        hist = [{'id': 'older_2015', 'effective_date': '2015-03-15'}]
        ev = [{
            'event_id': 'older_2020_amendment',
            'kind': 'amendment',
            'effective': '2020-02-29',
            'old_editions': ['older_2015'],
            'new_editions': ['older'],
        }]
        got = render_dated_references(
            self.c, self.s, self.r, self.edges,
            historical_editions=hist, edition_events=ev,
        )
        self.assertIn('⟨.corpus "older", 20200229, none⟩', got)
        self.assertIn('⟨.corpus "newer", 20250901, none⟩', got)
        self.assertIn('⟨.corpus "older_2015", 20150315, some (20200229, .superseded)⟩', got)
        self.assertIn('⟨.provision "older" ⟨32, 0⟩ [1], 20200229, some (20250901, .repealed)⟩', got)
        self.assertNotIn('⟨.provision "older" ⟨32, 0⟩ [2]', got)

    def test_provision_windows_support_deep_paths_and_reject_invalid_events(self):
        self.s['older'][32] = S(
            paragraphs=[S(para_no=1), S(para_no=2)],
            child_paths=[[1, 5], [1, 5, 3], [1, 5, 4]],
        )
        self.r = [
            dict(law_id='older', article=32, paragraph=1, path=[1, 5, 3], end_reason='repealed',
                 authority_id='newer', authority_article=21, effective_date='2025-09-01'),
            dict(law_id='older', article=32, paragraph=1, path=[1, 5, 4], end_reason='expired',
                 authority_id='newer', authority_article=21, effective_date='2025-09-01'),
        ]
        got = self.output()
        self.assertIn('⟨.provision "older" ⟨32, 0⟩ [1, 5, 3], 20200229, some (20250901, .repealed)⟩', got)
        self.assertIn('⟨.provision "older" ⟨32, 0⟩ [1, 5, 4], 20200229, some (20250901, .expired)⟩', got)
        # Deep-path repeals must NOT corrupt legacy paragraph-wide `windows`/`events`.
        self.assertNotIn('⟨⟨"older", 32, 0, 1⟩, 20200229, some 20250901⟩', got)

        bad_ev = [{
            'event_id': 'bad_end',
            'kind': 'amendment',
            'effective': '2015-03-15',
            'old_editions': ['older_2015'],
            'new_editions': ['older'],
        }]
        with self.assertRaisesRegex(ValueError, 'Invalid edition timeline'):
            render_dated_references(
                self.c, self.s, [], [],
                historical_editions=[{'id': 'older_2015', 'effective_date': '2015-03-15'}],
                edition_events=bad_ev,
            )

        for bad_path, regex in (
            ([1, 0], 'Invalid structural path'),
            ([1, True], 'Invalid structural path'),
            ([2, 1], 'disagrees with paragraph'),
            ([1, 5, 9], 'Unknown deep structural path'),
        ):
            with self.subTest(bad_path=bad_path):
                self.r = [dict(law_id='older', article=32, paragraph=1, path=bad_path,
                               authority_id='newer', authority_article=21, effective_date='2025-09-01')]
                with self.assertRaisesRegex(ValueError, regex):
                    self.output()

    def test_nested_provision_and_edition_overflow_rejected(self):
        ev = [{
            'event_id': 'older_repeal',
            'kind': 'repeal',
            'effective': '2025-01-01',
            'old_editions': ['older'],
            'new_editions': [],
        }]
        with self.assertRaisesRegex(ValueError, 'exceeds edition end'):
            render_dated_references(self.c, self.s, self.r, self.edges, edition_events=ev)

        self.s['older'][32] = S(
            paragraphs=[S(para_no=1), S(para_no=2)],
            child_paths=[[1, 5]],
        )
        nested_rows = [
            dict(law_id='older', article=32, paragraph=1, path=[1],
                 authority_id='newer', authority_article=21, effective_date='2025-09-01'),
            dict(law_id='older', article=32, paragraph=1, path=[1, 5],
                 authority_id='newer', authority_article=21, effective_date='2026-01-01'),
        ]
        with self.assertRaisesRegex(ValueError, 'Nested provision repeal date'):
            render_dated_references(self.c, self.s, nested_rows, self.edges)

    def test_unlinked_historical_editions_have_no_corpus_window(self):
        unlinked = {"id": "unlinked", "effective_date": "2015-03-15"}
        output = render_dated_references(self.c, self.s, [], [], historical_editions=[unlinked])
        self.assertNotIn('.corpus "unlinked"', output)
        self.assertIn('.corpus "older"', output)

    def test_repeal_location_fields_checked_before_lookup(self):
        row = dict(article=1, paragraph=1, path=[1], authority_id="basis", authority_article=1)
        # No index operations are possible until every field passes validation.
        statutes = object()

        def reject(candidate, field):
            edition = dict(id="law", repealed_paragraphs=[candidate])
            with self.subTest(candidate=candidate):
                with self.assertRaisesRegex(ValueError, rf"law.*\b{field}\b"):
                    collect_repeal_rows([edition], statutes, {"law"})

        for field in ("article", "paragraph", "authority_id", "authority_article"):
            reject({k: v for k, v in row.items() if k != field}, field)
            for value in (None, True, False, 1.0, 0, -1, [], {}):
                reject(dict(row, **{field: value}), field)
        for field in ("article", "paragraph", "authority_article"):
            reject(dict(row, **{field: "1"}), field)
        for field in ("article", "authority_article"):
            for value in (ArticleId(True, 1), ArticleId(1, 1.0), ArticleId(1, False)):
                reject(dict(row, **{field: value}), field)
        for value in ("", " "):
            reject(dict(row, authority_id=value), "authority_id")
        for path in (None, "1", [True], [1.0], [1, False], [1, 0], [1, -1], [2]):
            reject(dict(row, path=path), "path")

    def test_direct_repeal_window_checks_article_before_lookup(self):
        self.r[0]["article"] = []
        with self.assertRaisesRegex(ValueError, "older.*article"):
            self.output()

    def test_repeal_scope_and_inserted_article_keys(self):
        target, basis = ArticleId(17, 1), ArticleId(21, 2)
        section = S(paragraphs=[S(para_no=1)], child_paths=[[1, 2, 3]])
        statutes = {"law": {target: section}, "basis": {basis: S()}}
        row = dict(article=target, paragraph=1, authority_id="basis", authority_article=basis)

        def collect(candidate):
            edition = dict(id="law", repealed_paragraphs=[candidate])
            return collect_repeal_rows([edition], statutes, {"law"})

        for candidate in (row, dict(row, path=[1])):
            self.assertEqual(collect(candidate), ([dict(candidate, law_id="law")], {("law", target, 1)}))
        for path in ([], (1, 2, 3)):
            candidate = dict(row, path=path)
            self.assertEqual(collect(candidate), ([dict(candidate, law_id="law")], set()))
        for field, value in (("article", 17), ("paragraph", 2), ("path", [1, 2, 4]),
                             ("authority_id", "missing"), ("authority_article", 21)):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, rf"law.*\b{field}\b"):
                collect(dict(row, **{field: value}))

        statutes["law"][target] = S(paragraphs=[S(para_no=1)])
        with self.assertRaisesRegex(ValueError, "law.*path"):
            collect(dict(row, path=[1, 2, 3]))

    def test_collects_deep_repeals_without_marking_parent_citations(self):
        self.s["older"][32] = S(
            paragraphs=[S(para_no=1), S(para_no=2)], child_paths=[[1, 1], [1, 2]]
        )
        shared = dict(article=32, paragraph=1, authority_id="newer", authority_article=21,
                      effective_date="2025-09-01")
        editions = [dict(self.c[0], repealed_paragraphs=[
            dict(shared, path=[1, 1]), dict(shared, path=[1, 2])
        ]), self.c[1]]
        rows, legacy = collect_repeal_rows(editions, self.s, {"older", "newer"})
        self.assertEqual(legacy, set())
        output = render_dated_references(editions, self.s, rows, self.edges)
        for item in (1, 2):
            self.assertIn(f'.provision "older" ⟨32, 0⟩ [1, {item}]', output)
        self.assertNotIn('.provision "older" ⟨32, 0⟩ [1],', output)

    def test_historical_edition_partial_repeal_supported(self):
        hist = [{'id': 'older_2015', 'effective_date': '2015-03-15'}]
        self.s['older_2015'] = {32: S(paragraphs=[S(para_no=1), S(para_no=2)])}
        ev = [{
            'event_id': 'older_amendment',
            'kind': 'amendment',
            'effective': '2020-02-29',
            'old_editions': ['older_2015'],
            'new_editions': ['older'],
        }]
        rows = [dict(law_id='older_2015', article=32, paragraph=1,
                     authority_id='newer', authority_article=21, effective_date='2018-01-01')]
        # Authority must be in force by repeal date; use older_2015's sibling authority
        self.c[1]['effective_date'] = '2018-01-01'
        got = render_dated_references(
            self.c, self.s, rows, [], historical_editions=hist, edition_events=ev,
        )
        self.assertIn('⟨.provision "older_2015" ⟨32, 0⟩ [1], 20150315, some (20180101, .repealed)⟩', got)
        self.assertNotIn('⟨⟨"older_2015", 32, 0,', got)
