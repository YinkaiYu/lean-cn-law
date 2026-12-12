"""Offline ordering and cutoff checks for same-actor tension candidates."""

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

from compile_national_norms import screen_tensions  # noqa: E402


def screen(norms):
    return screen_tensions(
        {"test": norms},
        {"test": {"title_zh": "合成样例", "department": "test"}},
    )


class TestTensionOrdering(unittest.TestCase):
    duty = dict(article="1", para=1, who="测试主体", kind="duty", what="保存测试记录", quote="甲")
    ban = dict(duty, para=2, kind="prohibition", quote="乙")

    def test_tied_cutoff(self):
        for count in (2499, 2500, 2501):
            with self.subTest(count=count):
                norms = [self.duty] + [dict(self.ban, para=i + 2) for i in range(count)]
                forward = screen(norms)
                backward = screen(norms[::-1])
                self.assertEqual(len(forward), min(count, 2500))
                self.assertEqual([c["norm_b"]["para"] for c in forward],
                                 list(range(2, min(count, 2500) + 2)))
                for a, b in zip(forward, backward, strict=True):
                    self.assertEqual(a, b)

    def test_same_article_different_rules(self):
        norms = [
            self.duty,
            dict(self.duty, para=3),
            dict(self.duty, kind="permission"),
            dict(self.duty, what="保存测试记录副本"),
            dict(self.duty, quote="丙"),
            self.ban,
            dict(self.ban, kind="exemption"),
            dict(self.ban, quote="丁"),
        ]
        forward = screen(norms)
        self.assertEqual(len(forward), 15)
        self.assertEqual(forward, screen(norms[::-1]))
