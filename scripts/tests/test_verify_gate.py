#!/usr/bin/env python3
"""Unit tests for the verify.py proof gate (no Lean build or network required)."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify  # noqa: E402


class PublicTheoremCollectionTests(unittest.TestCase):
    def collect(self, source: str) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Sample.lean"
            path.write_text(source, encoding="utf-8")
            return verify.collect_public_theorems(path)

    def test_collects_public_lemma_like_theorem(self) -> None:
        self.assertEqual(
            self.collect("lemma foo : True := trivial\n"),
            ["foo"],
        )

    def test_collects_theorem_unchanged(self) -> None:
        self.assertEqual(
            self.collect("theorem bar : True := trivial\n"),
            ["bar"],
        )

    def test_excludes_private_lemma_and_private_theorem(self) -> None:
        source = (
            "private lemma hiddenLemma : True := trivial\n"
            "private theorem hiddenTheorem : True := trivial\n"
            "lemma visible : True := trivial\n"
        )
        self.assertEqual(self.collect(source), ["visible"])

    def test_applies_namespace_prefix_to_lemma(self) -> None:
        source = (
            "namespace Demo\n"
            "lemma inside : True := trivial\n"
            "end Demo\n"
            "lemma outside : True := trivial\n"
        )
        self.assertEqual(self.collect(source), ["Demo.inside", "outside"])

    def test_collects_attributed_public_lemma(self) -> None:
        self.assertEqual(
            self.collect("@[simp] protected noncomputable lemma bar : True := trivial\n"),
            ["bar"],
        )

    def test_collects_unicode_and_universe_names(self) -> None:
        source = (
            "theorem foo.{u} : True := trivial\n"
            "lemma 定理 : True := trivial\n"
            "lemma «foo bar» : True := trivial\n"
        )
        self.assertEqual(self.collect(source), ["foo", "定理", "«foo bar»"])

    def test_ignores_lemma_in_comments_and_strings(self) -> None:
        source = (
            "-- lemma lineComment : True := trivial\n"
            "/- lemma blockComment : True := trivial -/\n"
            'def s : String := "lemma inString"\n'
            "lemma real : True := trivial\n"
        )
        self.assertEqual(self.collect(source), ["real"])


class ForbiddenProofPlaceholderTests(unittest.TestCase):
    def test_flags_axiom_and_opaque(self) -> None:
        for keyword in ("axiom", "opaque"):
            with self.subTest(keyword=keyword):
                issues = verify.find_forbidden_proof_placeholders(
                    f"{keyword} mystery : Nat\n"
                )
                self.assertIn("custom axiom declaration", issues)

    def test_flags_private_and_attributed_axiom_opaque(self) -> None:
        for source in (
            "private axiom hidden : False\n",
            "@[simp] opaque hiddenOpaque : Nat\n",
            "noncomputable opaque hiddenOpaque2 : Nat\n",
        ):
            with self.subTest(source=source):
                self.assertIn(
                    "custom axiom declaration",
                    verify.find_forbidden_proof_placeholders(source),
                )

    def test_constant_is_not_a_declaration_keyword(self) -> None:
        for source in (
            "def constant : Nat := 1\n",
            "theorem eqc : constant = 1 := rfl\n",
            "theorem t : True := by let constant := 1; trivial\n",
        ):
            with self.subTest(source=source):
                self.assertEqual(verify.find_forbidden_proof_placeholders(source), [])

    def test_ignores_escaped_identifier_containing_opaque(self) -> None:
        self.assertEqual(
            verify.find_forbidden_proof_placeholders("def «my opaque name» := 1\n"),
            [],
        )

    def test_print_axioms_is_not_a_declaration(self) -> None:
        self.assertEqual(
            verify.find_forbidden_proof_placeholders("#print axioms CnLaw.foo\n"),
            [],
        )

    def test_flags_sorry_and_admit(self) -> None:
        for keyword in ("sorry", "admit", "native_decide"):
            with self.subTest(keyword=keyword):
                self.assertIn(
                    "sorry/admit/native_decide",
                    verify.find_forbidden_proof_placeholders(f"theorem t : True := by {keyword}\n"),
                )

    def test_ignores_keywords_in_comments_and_strings(self) -> None:
        source = (
            "-- axiom fake : False\n"
            "/- constant block : Nat -/\n"
            'def s : String := "opaque in string"\n'
            "lemma clean : True := trivial\n"
        )
        self.assertEqual(verify.find_forbidden_proof_placeholders(source), [])


if __name__ == "__main__":
    unittest.main()
