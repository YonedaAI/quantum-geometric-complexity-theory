"""Offline checks for tracker status and independently validated evidence."""
import json
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import Mock, patch

import jobs
from verification import replay


class JobTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        swap = patch.object(jobs, "WORK", self.root)
        swap.start()
        self.addCleanup(swap.stop)
        (self.root / "codex").mkdir()
        self.log = self.root / "log"
        self.job = dict(label="demo", provider="codex", model="test", log="log",
                        name="demo", pid=17, start=time.time() - 4)
        self.path = self.root / "demo.json"

    def read(self, processes=None, **changes):
        self.path.write_text(json.dumps({**self.job, **changes}))
        return jobs.read_job(self.path, processes or {})

    def test_science_review_needs_a_final_answer(self):
        running = self.read({17: "agy"}, provider="agy")
        self.assertEqual(jobs.active_counts([running])["agents"], 1)
        self.assertEqual(running["detail"], "Awaiting review")
        self.log.write_text("warning: only a diagnostic\n")
        self.assertEqual(self.read(provider="agy", exit=0)["state"], "Blocked")
        self.log.write_text("Early return\n[agy] print timeout after 10m0s\n")
        self.assertEqual(self.read(provider="agy", exit=0)["detail"], "Review timed out")
        timeout = self.read(provider="agy", exit=3)
        self.assertEqual((timeout["state"], timeout["detail"]), ("Blocked", "Review timed out"))
        self.log.write_text("warning: only a diagnostic\nThe proof needs an extra hypothesis.\n")
        done = self.read(provider="agy", exit=0, attempt=2)
        self.assertEqual(done["state"], "Completed")
        note = jobs.evidence(self.path, json.loads(self.path.read_text()))[1]["Research note"]
        self.assertEqual(note, "The proof needs an extra hypothesis.")
        review = "Review of the log\nerror: a quoted diagnostic\nwarning: a quoted warning"
        self.log.write_text(review)
        self.assertEqual(jobs.evidence(self.path, json.loads(self.path.read_text()))[1]["Research note"],
                         review)

    def test_local_routes_reject_nonlocal_hosts(self):
        for path in ("/", "/api/jobs", "/api/status", "/api/credits", "/results/demo/0"):
            with self.subTest(path=path):
                handler = Mock(path=path, headers={"Host": "example.org:8765"})
                handler.server.server_port = 8765
                jobs.Handler.do_GET(handler)
                handler.send_error.assert_called_once_with(403)

    def test_missing_output_is_not_success(self):
        self.assertEqual(self.read(exit=0)["state"], "Blocked")
        note = self.root / "codex" / "demo.md"
        note.write_text("  \n")
        self.assertEqual(self.read(exit=0)["state"], "Blocked")
        note.write_text("A counterexample")
        done = self.read(exit=0)
        self.assertEqual(done["state"], "Completed")
        self.assertEqual(jobs.completed_outputs([done]), {"Research note": 1})

    def test_recoverable_cli_errors_and_crashes(self):
        self.log.write_text("ERROR: max_output_tokens")
        self.assertEqual(self.read(exit=1)["detail"], "Output limit reached")
        self.assertEqual(self.read(exit=1)["state"], "Blocked")
        self.assertEqual(self.read(exit=-11)["state"], "Failed")
        self.assertEqual(self.read({17: "codex"}, attempt=3)["state"], "Retrying")
        self.assertEqual(self.read({17: "another"})["state"], "Unknown")

    def test_active_transport_retry_is_visible(self):
        process = {17: "codex"}
        self.log.write_text("ERROR: Reconnecting... 3/5\n")
        step = self.read(process)
        self.assertEqual((step["state"], step["detail"]), ("Retrying", "Reconnecting 3/5"))
        self.assertEqual(self.read(exit=1)["state"], "Blocked")
        with self.log.open("a") as out:
            out.write("warning: Falling back from WebSockets to HTTPS transport.\n")
        self.assertEqual(self.read(process)["state"], "Retrying")
        with self.log.open("a") as out:
            out.write("Received output\n")
        self.assertEqual(self.read(process)["state"], "Running")

    def test_credit_sample_reports_only_fresh_selected_balance(self):
        stamp = "2026-12-31T00:00:00Z"
        now = jobs.datetime.fromisoformat(stamp.replace("Z", "+00:00")).timestamp()
        credits = dict(remaining=27654.99, updatedAt=stamp, balanceReadSucceeded=True)
        record = dict(provider="codex", credits=credits, account="must not appear")
        with patch.object(jobs.subprocess, "run") as run, patch.object(jobs.time, "time", return_value=now) as clock:
            run.return_value.stdout = json.dumps([record])
            self.assertEqual(jobs.credit_sample(), {"remaining": 27654, "at": int(now)})
            clock.return_value = now + 241
            self.assertIsNone(jobs.credit_sample())
            clock.return_value = now
            for bad in ([], [record, record], [dict(record, provider="other")],
                        [dict(record, credits=dict(credits, balanceReadSucceeded=False))],
                        [dict(record, credits=dict(credits, remaining=None))]):
                run.return_value.stdout = json.dumps(bad)
                self.assertIsNone(jobs.credit_sample())
            run.side_effect = FileNotFoundError()
            self.assertIsNone(jobs.credit_sample())

    def test_claude_result_only(self):
        self.log.write_text(json.dumps(dict(type="result", result="Returned note", internal="private")))
        row = self.read(provider="claude", exit=0, end=time.time())
        self.assertEqual(jobs.evidence(self.path, json.loads(self.path.read_text()))[1],
                         {"Research note": "Returned note"})
        self.assertEqual(row["state"], "Completed")

    def test_main_work_separate_from_agents(self):
        source = self.root / "session-work.json"
        self.assertIsNone(jobs.main_work())
        source.write_text("not json")
        self.assertIsNone(jobs.main_work())
        source.write_text(json.dumps(dict(label="Boundary recovery", sources=["Test"])))
        with patch.object(jobs, "ROOT", self.root):
            self.assertEqual(jobs.main_work(), dict(label="Boundary recovery", edit=""))
            self.assertEqual(jobs.active_counts(jobs.snapshot())["agents"], 0)

    def test_lean_progress_and_error_share_the_diagnostic_stream(self):
        self.log.write_text('{"text":"[1/2]"}')
        err = self.root / "worker.err"
        err.write_text("[17/23] tasks\n")
        row = self.read({17: "lake"}, provider="lean", stderr=err.name)
        self.assertEqual((row["state"], row["detail"]), ("Running", "17/23 tasks"))
        err.write_text("error: build failed\n")
        row = self.read(provider="lean", stderr=err.name)
        self.assertEqual((row["state"], row["detail"]), ("Blocked", "Build needs correction"))

    def test_missing_build(self):
        self.log.write_text("warning: QGCT demo")
        self.assertEqual(self.read(provider="lean", exit=0)["state"], "Blocked")
        self.log.write_text("Build completed successfully (8156 jobs).")
        self.assertEqual(self.read(provider="lean", exit=0)["state"], "Completed")

    def test_thread_age_and_activity_are_independent(self):
        now = int(time.time())
        self.path.write_text(json.dumps({**self.job, "provider": "native", "start": now - 63000,
                                         "seen": now, "sources": ["Test"]}))
        with patch.object(jobs, "ROOT", self.root):
            source = self.root / "lean/QGCT/Test/Current.lean"
            source.parent.mkdir(parents=True)
            source.write_text("private draft contents")
            live = jobs.read_job(self.path, {}, {"demo": now - 20})
            self.assertEqual(live["state"], "Running")
            self.assertGreaterEqual(live["elapsed"], 63000)
            self.assertEqual(live["seen"], now - 20)
            self.assertIn("Current.lean", live["edit"])
            self.assertNotIn("private draft", str(live))
            for branches in ({}, {"demo": now - 600}, {"demo": now + 90}):
                stale = jobs.read_job(self.path, {}, branches)
                self.assertEqual(stale["state"], "Unknown")
                self.assertGreaterEqual(stale["elapsed"], 63000)
                self.assertEqual(jobs.active_counts([stale])["agents"], 0)
            source.unlink()
            self.assertEqual(jobs.read_job(self.path, {})["edit"], "")

    def test_declined(self):
        (self.root / "claude").mkdir()
        (self.root / "claude" / "demo.json").write_text(json.dumps(
            dict(is_error=True, stop_reason="refusal")))
        self.assertEqual(self.read(provider="claude")["state"], "Blocked")

    def test_claude_child_and_warning(self):
        self.log.write_text("Warning: this sign-in can end at any time. private details")
        job = dict(provider="claude", child=18, executable="Python")
        live = self.read({17:"Python", 18:"claude"}, **job)
        self.assertEqual((live["state"], live["tool_pid"]), ("Running", 18))
        self.assertIn("sign-in may expire", live["detail"])
        self.assertNotIn("private details", str(live))
        self.assertEqual(self.read({18:"claude"}, **job)["state"], "Running")
        self.assertEqual(self.read({18:"unrelated"}, **job)["state"], "Unknown")
        self.assertIsNone(self.read({18:"claude"}, exit=1, **job)["tool_pid"])

    def test_revision_is_limited_to_replay_commit_ids(self):
        self.path = self.root / "replay-abc1234.json"
        replay_job = self.read({17: "lake"}, provider="lean")
        self.assertEqual(replay_job["revision"], "abc1234")
        self.assertIn("abc1234", jobs.telemetry(replay_job))
        self.assertNotIn("revision", self.read(provider="codex"))
        for name in ("replay-old", "replay-1234", "replay-abcdefg", "build-abcdef0"):
            self.path = self.root / (name + ".json")
            self.assertNotIn("revision", self.read(provider="lean"))

    def test_replay_requires_sandbox_all_four_and_standard_axioms(self):
        self.path = self.root / "replay-demo.json"
        success = {"judgement": "success"}
        data = dict(version="0.2.0", sandboxed=True, judgement="accepted",
                    report=dict(build_report=success, resolve_dependencies=success,
                                kernel_reports={name: success for name in replay.KERNELS},
                                check_axioms={"judgement": "success", "output": {
                                     "str": {"string": "Uses axioms: propext"}}}))
        def check(want):
            self.log.write_text(json.dumps(data))
            self.assertEqual(self.read(provider="lean", exit=0)["state"], want)

        check("Completed")
        data["sandboxed"] = False
        check("Blocked")
        data["sandboxed"] = True
        line = data["report"]["check_axioms"]["output"]["str"]
        line["string"] += ", sorryAx"
        check("Blocked")
        line["string"] = "Uses axioms: propext"
        del data["report"]["kernel_reports"]["con-ron"]
        check("Blocked")


if __name__ == "__main__":
    unittest.main()
