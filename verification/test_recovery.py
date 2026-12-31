"""Offline tests with real local subprocesses and synthetic thread-scoped telemetry."""
import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest
from unittest.mock import patch

import jobs
from verification import note, session, worker


class RecoveryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for owner in (jobs, worker):
            p = patch.object(owner, "WORK", self.root)
            p.start()
            self.addCleanup(p.stop)
        self.record = self.root / "jobs/demo.json"
        self.limit = "API Error: Claude's response exceeded the 128000 output token maximum."

    def invoke(self, steps, recover=False):
        def command(provider, model, effort, prompt, output):
            self.assertEqual((provider, model), ("claude", "test"))
            if effort == "high":
                self.assertIn("one tractable subclaim", prompt)
            code, msg = steps.pop(0)
            return [sys.executable, "-c", "import sys;print(sys.argv[1]);sys.exit(int(sys.argv[2]))",
                    msg, str(code)]
        with patch.object(note, "command", side_effect=command):
            return note.run("demo", "Demo", "Geometric inequality", "claude", "test", "max",
                            recover=recover)

    def test_shorter_retry_has_original_evidence(self):
        self.assertEqual(self.invoke([(1, "Warning: this sign-in expires\n" + self.limit),
                                      (0, "Proof of a lemma")]), 0)
        job = jobs.read_job(self.record, {})
        self.assertEqual(job["state"], "Completed")
        self.assertEqual(job["effort"], "high")
        self.assertIn("128,000 tokens", job["previous"])
        self.assertEqual(job["links"], ["Research note"])
        backup, = (self.root / "checkpoints/history/demo").glob("*/logs.log")
        self.assertIn(self.limit, backup.read_text())
        with self.assertRaises(ValueError):
            self.invoke([], recover=True)
        with self.assertRaises(ValueError):
            self.invoke([])

    def test_exactly_one_retry(self):
        self.assertEqual(self.invoke([(1, self.limit), (1, self.limit)]), 1)
        job = jobs.read_job(self.record, {})
        self.assertEqual(job["state"], "Blocked")
        self.assertEqual(job["detail"], "Attempt 2 · Output limit reached (128,000 tokens)")
        with self.assertRaises(ValueError):
            self.invoke([], recover=True)

    def test_service_block_is_never_retried(self):
        problem = "stream disconnected before completion: Request blocked."
        self.assertEqual(self.invoke([(1, self.limit + " " + problem)]), 1)
        job = jobs.read_job(self.record, {})
        self.assertEqual((job["state"], job["detail"]), ("Blocked", "Request blocked by service"))
        with self.assertRaises(ValueError):
            self.invoke([], recover=True)

    def test_explicit_recovery_and_unchanged_jobs(self):
        worker.run("demo", "Demo", "claude", "test", "max",
                   [sys.executable, "-c", "import sys;print(sys.argv[1]);sys.exit(1)", self.limit])
        self.assertEqual(self.invoke([(0, "A note")], recover=True), 0)
        self.assertEqual(json.loads(self.record.read_text())["attempt"], 2)
        with worker.exclusive("demo"):
            with self.assertRaises(SystemExit):
                with worker.exclusive("demo"):
                    self.fail("Should not have acquired a second lock")

    def failed_codex(self):
        text = ("sandbox: read-only\nuser\n" + note.PREFIX + "A lemma\n\n"
                "ERROR: Reconnecting... 5/5\n" + worker.DECODE_FAILURE + "\n")
        status = worker.run("demo", "Demo", "codex", "test", "persistent",
                            [sys.executable, "-c", "import sys;print(sys.argv[1]);sys.exit(1)", text])
        self.assertEqual(status, 1)
        return self.root / "logs/demo.log", self.root / "codex/demo.md"

    def test_codex_response_decode_recovery(self):
        log, out = self.failed_codex()
        original = json.loads(self.record.read_text())
        self.assertEqual(jobs.read_job(self.record, {})["detail"], worker.DECODE_REASON)
        before = log.read_bytes()
        out.parent.mkdir(exist_ok=True)
        out.touch()

        def shorter(provider, model, effort, prompt, output):
            self.assertEqual((provider, model, effort), ("codex", "test", "high"))
            self.assertEqual(prompt, note.SHORT + "A lemma")
            self.assertEqual(output, out)
            return [sys.executable, "-c", "import pathlib,sys;pathlib.Path(sys.argv[1]).write_text('A proof')",
                    str(output)]

        with patch.object(note, "command", side_effect=shorter):
            self.assertEqual(note.run("demo", "Demo", "A lemma", "codex", "test", "high",
                                      recover=True), 0)
        self.assertEqual(jobs.read_job(self.record, {})["state"], "Completed")
        backup, = (self.root / "checkpoints/history/demo").glob("*/logs.log")
        self.assertEqual(backup.read_bytes(), before)
        self.assertEqual(json.loads(self.record.read_text())["attempt"], 2)
        with self.assertRaises(ValueError):
            note.run("demo", "Demo", "A lemma", "codex", "test", "high", recover=True)
        with self.assertRaises(ValueError):
            worker.run("demo", "Demo", "codex", "test", "high", [], recovery_of=original)

    def test_codex_transport_recovery_rejects_ambiguous_cases(self):
        log, out = self.failed_codex()
        text = log.read_text()
        with patch.object(note, "command", side_effect=AssertionError("No request allowed")):
            for issue in ["Request blocked", "rate limit", "authentication_error",
                          "stop_reason: refusal", "ERROR: another error", "ERROR: idled"]:
                log.write_text(text.replace("ERROR: Reconnecting", issue + "\nERROR: Reconnecting"))
                with self.assertRaises(ValueError):
                    note.run("demo", "Demo", "A lemma", "codex", "test", "high", recover=True)
            log.write_text(text)
            with self.assertRaises(ValueError):
                note.run("demo", "Demo", "A different lemma", "codex", "test", "high", recover=True)
            out.parent.mkdir(exist_ok=True)
            out.write_text("Partial")
            with self.assertRaises(ValueError):
                note.run("demo", "Demo", "A lemma", "codex", "test", "high", recover=True)
            self.assertEqual(out.read_text(), "Partial")

    def test_partial_record_is_local(self):
        self.record.parent.mkdir()
        self.record.write_text("{")
        with patch.object(jobs, "branch_times", return_value={}):
            self.assertEqual(jobs.snapshot()[0]["state"], "Unknown")

    def test_counts(self):
        kinds = ["Research branch", "Research branch", "Research note", "Lean build", "Kernel replay"]
        rows = [dict(kind=k, state="Running") for k in kinds]
        rows.extend([dict(kind="Research branch", state="Completed"),
                     dict(kind="Research note", state="Retrying")])
        self.assertEqual(jobs.active_counts(rows), dict(agents=4, builds=1, replays=1, other=0))

    def test_branch_scope(self):
        path = self.root / "state"
        with sqlite3.connect(path) as db:
            db.executescript("""
                CREATE TABLE threads (id, agent_path, updated_at, archived);
                CREATE TABLE thread_spawn_edges (parent_thread_id, child_thread_id, status);
                INSERT INTO threads VALUES ('x', '/root/a', 12, 0), ('y', '/root/b', 15, 0),
                                           ('z', '/root/c', 17, 0), ('w', '/root/d', 19, 1);
                INSERT INTO thread_spawn_edges VALUES ('current', 'x', 'open'), ('other', 'y', 'open'),
                                   ('current', 'z', 'closed'), ('current', 'w', 'open');
            """)
        self.assertEqual(session.branch_times(path, "current"), {"a": 12})
        self.assertEqual(session.branch_times(path, ""), {})

    def test_stream_scope_recovery_and_freshness(self):
        path = self.root / "db"
        self.assertEqual(session.stream_status(path, "mine")["state"], "unavailable")
        db = sqlite3.connect(path)
        self.addCleanup(db.close)
        db.execute("CREATE TABLE logs (id INTEGER PRIMARY KEY, ts, ts_nanos, level, target,"
                   "thread_id, feedback_log_body)")

        def put(thread, sec, ns, target, body):
            db.execute("INSERT INTO logs VALUES (NULL, ?, ?, 'DEBUG', ?, ?, ?)",
                       (sec, ns, target, thread, body))
            db.commit()
        put("mine", 100, 0, session.RETRY,
            "retrying response stream private-data retries=2 max_retries=5")
        put("another", 102, 0, session.OUTPUT, 'Output item item_type="message"')
        x = session.stream_status(path, "mine", 105)
        self.assertEqual(x["state"], "pending")
        self.assertIn("2/5", x["detail"])
        self.assertNotIn("private-data", str(x))
        self.assertEqual(session.stream_status(path, "mine", 300)["state"], "unconfirmed")
        put("mine", 100, 1, session.OUTPUT, 'Output item item_type="custom_tool_call" private-data')
        x = session.stream_status(path, "mine", 300)
        self.assertEqual(x["state"], "recovered")
        self.assertNotIn("private-data", str(x))
        self.assertEqual(session.stream_status(path, "")["state"], "unavailable")
        self.assertEqual(session.stream_status(path, "none")["state"], "unavailable")


if __name__ == "__main__":
    unittest.main()
