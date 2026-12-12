import unittest

from scripts.legal_numeric_parse import parse_at


class LegalNumericParseTest(unittest.TestCase):
    def test_strict_inclusive_and_negated_prefix(self):
        for text, op in (("不满十日", "lt"), ("十日以上", "ge"),
                         ("十日以下", "le"), ("不超过十日", "le"),
                         ("超过十日", "gt")):
            with self.subTest(text=text):
                value = parse_at(text, 0, len(text))
                self.assertIsNotNone(value)
                self.assertEqual((value.op, value.amount, value.unit), (op, 10, "calendarDay"))

    def test_preserve_source_and_units(self):
        source = "期限满六个月，另有十个工作日以内。"
        for quoted, unit, amount in (("满六个月", "calendarMonth", 6),
                                     ("十个工作日以内", "workingDay", 10)):
            i = source.index(quoted)
            token = parse_at(source, i, i + len(quoted))
            self.assertEqual((token.span, token.text, token.unit, token.amount),
                             ((i, i + len(quoted)), quoted, unit, amount))

    def test_no_heuristic_outside_selected_span(self):
        for text in ("平等", "十日", "同等效力", "不满十日且已申请"):
            self.assertIsNone(parse_at(text, 0, len(text)))
        self.assertIsNone(parse_at("十日以上", -1, 4))


class ChineseNumeralRegressionTest(unittest.TestCase):
    def test_integer_forms(self):
        from fractions import Fraction
        from scripts.legal_numeric_parse import parse_cn_number

        cases = (
            ("二〇二四", 2024), ("二零二四", 2024), ("一二三四", 1234),
            ("〇〇二", 2), ("零", 0), ("〇", 0), ("两", 2),
            ("十", 10), ("十一", 11), ("二十", 20), ("三十", 30),
            ("一百", 100), ("一百零二", 102), ("一百二十三", 123),
            ("一千零一十", 1010), ("两千三百四十五", 2345),
            ("零十", 0), ("零百", 0), ("〇千", 0),
            ("零万", 0), ("〇亿", 0), ("零万亿", 0),
            ("两万零三十", 20030), ("一万零一", 10001),
            ("一亿二千万三千四百五十六", 120003456),
            ("一亿零一万零一", 100010001),
            ("一万亿", 10**12), ("一万二千亿", 12 * 10**11),
            ("一万零一亿", 10001 * 10**8),
            ("一万亿零三万", 10**12 + 30000),
            ("二〇二四万", 20240000), ("1万亿", 10**12),
        )
        for text, expected in cases:
            with self.subTest(text=text):
                value = parse_cn_number(text)
                self.assertIsInstance(value, Fraction)
                self.assertEqual(value, Fraction(expected))

    def test_exact_fractions(self):
        from fractions import Fraction
        from scripts.legal_numeric_parse import parse_cn_number

        for text, expected in (
            ("一点五", Fraction(3, 2)), ("零点〇〇一", Fraction(1, 1000)),
            ("二〇二四点零一", Fraction(202401, 100)),
            ("1.5万", Fraction(15000)), ("0.001", Fraction(1, 1000)),
            ("0.00001万", Fraction(1, 10)), ("0.0亿", Fraction(0)),
            ("0.5万亿", Fraction(500000000000)),
        ):
            with self.subTest(text=text):
                value = parse_cn_number(text)
                self.assertIsInstance(value, Fraction)
                self.assertEqual(value, expected)

    def test_source_spans_units_and_comparisons(self):
        cases = (
            ("二〇二四元以下", "le", 2024, "yuan"),
            ("一万亿元以下", "le", 10**12, "yuan"),
            ("零万元以下", "le", 0, "yuan"),
            ("三十个工作日以内", "le", 30, "workingDay"),
            ("超过一百零二元", "gt", 102, "yuan"),
            ("两万零三十人以上", "ge", 20030, "count"),
            ("不满十日", "lt", 10, "calendarDay"),
            ("不超过零元", "le", 0, "yuan"),
            ("一点零元以下", "le", 1, "yuan"),
            ("15万元以下", "le", 150000, "yuan"),
        )
        source = "前文：" + "；".join(c[0] for c in cases) + "。后文"
        for quote, op, amount, unit in cases:
            with self.subTest(quote=quote):
                start = source.index(quote)
                end = start + len(quote)
                token = parse_at(source, start, end)
                self.assertIsNotNone(token)
                self.assertEqual((token.op, token.amount, token.unit, token.span, token.text),
                                 (op, amount, unit, (start, end), quote))
                self.assertEqual(source[slice(*token.span)], token.text)

    def test_reject_malformed_without_fabricating_values(self):
        from scripts.legal_numeric_parse import parse_cn_number

        for text in (
            "", "万", "亿", "百", "千", "万亿", "一万万", "一亿亿",
            "一亿万", "一二十", "两三", "十十", "一百一千", "一百二",
            "一万三", "一百零", "一万零", "一百零零二", "十零二",
            "一百零二十", "零万三千", "一万零二三", "一亿零一千万",
            "一点", "一点五点六", "1.5点二", "一点两", "一 点五", "1,000",
            "1二", "1万2", "一点五万",
        ):
            with self.subTest(text=text):
                self.assertIsNone(parse_cn_number(text))
                quote = text + "元以下"
                self.assertIsNone(parse_at(quote, 0, len(quote)))

    def test_parse_at_keeps_integer_only_contract(self):
        for text in ("一点五元以下", "0.001元以下", "1.5万元以下", "一点五日以内"):
            with self.subTest(text=text):
                self.assertIsNone(parse_at(text, 0, len(text)))
