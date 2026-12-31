"""Exercise serialization using a real subprocess and temporary locks, without Lake."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from verification import worker


class ReplayLockTests(unittest.TestCase):
    def test_reservation_and_serialization(self):
        child = """
from pathlib import Path
import sys
from verification import worker
worker.WORK = Path(sys.argv[1])
with worker.replay_slot('working-tree'):
    (worker.WORK/'entered').touch()
"""
        with tempfile.TemporaryDirectory() as root, patch.object(worker, "WORK", Path(root)):
            with worker.replay_slot("abcd123"):
                with self.assertRaisesRegex(SystemExit, "Already running"):
                    with worker.replay_slot("abcd123"):
                        self.fail("the same key entered twice")
                proc = subprocess.Popen([sys.executable, "-B", "-c", child, root],
                                        cwd=worker.ROOT, stderr=subprocess.PIPE, text=True)
                self.addCleanup(self.finish, proc)
                self.assertIn("Queued working-tree", proc.stderr.readline())
                self.assertIsNone(proc.poll())
                self.assertFalse((Path(root) / "entered").exists())
            self.assertEqual(proc.wait(timeout=10), 0)
            self.assertTrue((Path(root) / "entered").is_file())

    @staticmethod
    def finish(proc):
        if proc.poll() is None:
            proc.kill()
        proc.communicate(timeout=10)

    def test_builds_overlap_only_above_reserve(self):
        with tempfile.TemporaryDirectory() as root, patch.object(worker, "WORK", Path(root)), \
                patch.object(worker.shutil, "disk_usage") as usage, \
                patch.object(worker, "processes", return_value={}):
            limit = 100 * 1024**3
            usage.return_value.free = limit
            with worker.build_slot(root):
                with worker.build_slot(root):
                    pass
                usage.return_value.free = limit - 1
                with self.assertRaisesRegex(SystemExit, "cleanup"):
                    with worker.build_slot(root):
                        self.fail("low-space parallel build")
            with worker.build_slot(root):
                usage.return_value.free = limit + 1
                with self.assertRaisesRegex(SystemExit, "serial"):
                    with worker.build_slot(root):
                        self.fail("overlap with a low-space build")

    def test_low_space_preserves_external_build(self):
        with tempfile.TemporaryDirectory() as root, patch.object(worker, "WORK", Path(root)), \
                patch.object(worker.shutil, "disk_usage") as usage, \
                patch.object(worker, "processes", return_value={123: "lake"}):
            usage.return_value.free = 99 * 1024**3
            output = Path(root) / ".lake"
            output.mkdir()
            with self.assertRaisesRegex(SystemExit, "99 GiB"):
                with worker.build_slot(root):
                    self.fail("external build in use")
            self.assertTrue(output.is_dir())

    def test_diagnostics_do_not_corrupt_json_reports(self):
        with tempfile.TemporaryDirectory() as root, patch.object(worker, "WORK", Path(root)), \
                patch.object(worker.shutil, "disk_usage") as usage:
            usage.return_value.free = 110 * 1024**3
            tree = Path(root)
            program = "import sys; print('diagnostic', file=sys.stderr); print('[1]')"
            code = worker.run("compare-test", "Test", "lean", "Local", "",
                              [sys.executable, "-c", program], cwd=tree, separate_stderr=True)
            self.assertEqual(code, 0)
            job = json.loads((tree / "jobs/compare-test.json").read_text())
            self.assertEqual(json.loads((tree / job["log"]).read_text()), [1])
            self.assertEqual((tree / job["stderr"]).read_text().strip(), "diagnostic")

    def test_build_record_has_ownership_and_space(self):
        with tempfile.TemporaryDirectory() as root, patch.object(worker, "WORK", Path(root)), \
                patch.object(worker.shutil, "disk_usage") as usage:
            usage.return_value.free = 110 * 1024**3
            tree = Path(root)
            code = worker.run("test", "Test", "lean", "Local", "",
                              [sys.executable, "-c", "pass"], cwd=tree, build_owner="temporary")
            self.assertEqual(code, 0)
            job = json.loads((tree / "jobs/test.json").read_text())
            self.assertEqual(job["worktree"], str(tree))
            self.assertEqual(job["build_dir"], str(tree / ".lake"))
            self.assertEqual(job["build_owner"], "temporary")
            self.assertEqual(job["free_bytes_before_build"], 110 * 1024**3)

    def test_error_releases_both_locks(self):
        with tempfile.TemporaryDirectory() as root, patch.object(worker, "WORK", Path(root)):
            with self.assertRaises(ValueError):
                with worker.replay_slot("a"):
                    raise ValueError("proof rejected")
            with worker.replay_slot("a"):
                pass


if __name__ == "__main__":
    unittest.main()
