"""Offline regression tests for history-dependent mirror dates."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import china_law_mirror as clm  # noqa: E402


class MirrorHistoryDepthTests(unittest.TestCase):
    directory = "法律/测试法"
    article = directory + "/第001条.md"
    unrelated = "决定/其他决定/第001条.md"
    old_date = "2020-01-02"
    new_date = "2021-03-04"

    def git(self, repo: Path, *args: str, date: str | None = None) -> str:
        env = os.environ.copy()
        if date is not None:
            env["GIT_AUTHOR_DATE"] = env["GIT_COMMITTER_DATE"] = date + "T12:00:00+0000"
        return subprocess.check_output(
            ["git", "-C", str(repo), *args], text=True, encoding="utf-8", env=env,
        ).strip()

    def setUp(self) -> None:
        clean_env = {key: value for key, value in os.environ.items()
                     if not key.upper().startswith("GIT_")}
        clean_env.update({
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_AUTHOR_NAME": "Test Bot",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test Bot",
            "GIT_COMMITTER_EMAIL": "test@example.com",
        })
        env = patch.dict(os.environ, clean_env, clear=True)
        env.start()
        self.addCleanup(env.stop)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        source = self.root / "source"
        source.mkdir()
        self.git(source, "init", "--template=", "--quiet")
        for path, date in ((self.article, self.old_date), (self.unrelated, self.new_date)):
            file = source / path
            file.parent.mkdir(parents=True)
            file.write_text("第一条 测试。\n", encoding="utf-8")
            self.git(source, "add", "--", path)
            self.git(source, "commit", "--no-gpg-sign", "-m", date, date=date)
            if path == self.article:
                self.first = self.git(source, "rev-parse", "HEAD")
        self.head = self.git(source, "rev-parse", "HEAD")
        self.full, self.shallow = self.root / "full", self.root / "shallow"
        self.git(self.root, "clone", source.as_uri(), str(self.full))
        self.git(self.root, "clone", "--depth=1", source.as_uri(), str(self.shallow))
        for mirror in (self.full, self.shallow):
            clm.verify_pinned_mirror(mirror, scopes=("法律", "决定"), commit=self.head)
        self.assertEqual(self.git(self.full, "rev-parse", "--is-shallow-repository"), "false")
        self.assertEqual(self.git(self.shallow, "rev-parse", "--is-shallow-repository"), "true")
        self.paths = [self.directory, self.article, self.unrelated]
        self.expected = {
            self.directory: self.old_date, self.article: self.old_date,
            self.unrelated: self.new_date,
        }

    def test_full_history_dates_and_scope(self) -> None:
        self.assertEqual(clm.batch_git_last_dates(self.full, self.paths), self.expected)
        old = {self.directory: self.old_date, self.article: self.old_date}
        self.assertEqual(clm.batch_git_last_dates(self.full, self.paths, commit=self.first), old)
        self.assertEqual(clm.batch_git_last_dates(self.full, self.paths, scopes=("法律",)), old)

    def test_shallow_rejected_then_unshallow(self) -> None:
        history = clm.batch_git_directory_history(self.full, "法律", commit=self.head)
        self.assertEqual(set(history), {self.directory})
        self.assertEqual([(h["commit"], h["author_date"]) for h in history[self.directory]],
                         [(self.first, self.old_date)])
        for commit in (None, self.head):
            with self.subTest(commit=commit):
                with self.assertRaisesRegex(
                    ValueError, r"Last-date lookup requires a full mirror.*git fetch --unshallow.*full clone",
                ):
                    clm.batch_git_last_dates(self.shallow, self.paths, commit=commit)
        with self.assertRaises(ValueError) as error:
            clm.batch_git_directory_history(self.shallow, "法律", commit=self.head)
        self.assertEqual(str(error.exception),
                         "Directory history requires a full mirror. For a shallow clone, "
                         "run `git fetch --unshallow` in the mirror or use a full clone.")

        self.git(self.shallow, "fetch", "--unshallow")
        clm.verify_pinned_mirror(self.shallow, scopes=("法律", "决定"), commit=self.head)
        self.assertEqual(self.git(self.shallow, "rev-parse", "--is-shallow-repository"), "false")
        self.assertEqual(clm.batch_git_last_dates(self.shallow, self.paths, commit=self.head), self.expected)
        self.assertEqual(clm.batch_git_directory_history(self.shallow, "法律", commit=self.head), history)

    def test_empty_requests_need_no_history(self) -> None:
        for mirror in (self.full, self.shallow, self.root / "missing"):
            with self.subTest(mirror=mirror):
                self.assertEqual(clm.batch_git_last_dates(mirror, []), {})


class GitEnvironmentIsolationTests(unittest.TestCase):
    def test_inherited_git_environment_isolated_and_restored(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            sentinel = Path(tmp)
            pollution = {
                "GIT_DIR": str(sentinel / "git"),
                "GIT_WORK_TREE": str(sentinel),
                "GIT_INDEX_FILE": str(sentinel / "index"),
                "GIT_COMMON_DIR": str(sentinel / "common"),
                "GIT_OBJECT_DIRECTORY": str(sentinel / "objects"),
                "GIT_ALTERNATE_OBJECT_DIRECTORIES": str(sentinel / "alternate"),
                "GIT_CONFIG_PARAMETERS": "'core.bare=true'",
                "GIT_CONFIG_COUNT": "1",
                "GIT_CONFIG_KEY_0": "core.worktree",
                "GIT_CONFIG_VALUE_0": str(sentinel),
                "GIT_TEST_INHERITED": "sentinel",
            }
            with patch.dict(os.environ, {**pollution, "MIRROR_TEST_SENTINEL": tmp}):
                before = dict(os.environ)
                case = MirrorHistoryDepthTests("test_shallow_rejected_then_unshallow")
                try:
                    case.setUp()
                    self.assertTrue(pollution.keys().isdisjoint(os.environ))
                    self.assertEqual(os.environ["MIRROR_TEST_SENTINEL"], tmp)
                    case.test_shallow_rejected_then_unshallow()
                finally:
                    case.doCleanups()
                self.assertEqual(dict(os.environ), before)
            self.assertEqual(list(sentinel.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
