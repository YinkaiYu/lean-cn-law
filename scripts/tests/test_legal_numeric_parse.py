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

    def test_clipped_negation_is_not_a_positive_bound(self):
        for prefix, tail, expected in (("不得", "超过十日", "le"),
                                        ("不", "少于十日", "ge"),
                                        ("不", "满十日", "lt")):
            text = prefix + tail
            with self.subTest(text=text):
                self.assertIsNone(parse_at(text, len(prefix), len(text)))
                full = parse_at(text, 0, len(text))
                self.assertIsNotNone(full)
                self.assertEqual(full.op, expected)
        plain = "上限：超过十日。"
        self.assertEqual(parse_at(plain, 3, len(plain) - 1).op, "gt")

    def test_no_heuristic_outside_selected_span(self):
        for text in ("平等", "十日", "同等效力", "不满十日且已申请"):
            self.assertIsNone(parse_at(text, 0, len(text)))
        self.assertIsNone(parse_at("十日以上", -1, 4))
