"""Test bounded, local usage reporting without a live Codex session."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

import jobs
from verification import session


class UsageTests(unittest.TestCase):
    def test_counter_deltas_and_duplicates(self):
        baseline = (700, 40, 10, 11)
        newest = (998, 90, 48, 14)
        events = [(490, 1, 0, 1), baseline, (821, 52, 20, 13), newest, newest,
                  (1002, 120, 50, 18)]
        totals = session.recent_tokens(events, 1000)
        self.assertEqual(totals, dict(seconds=300, sampled=998, output=3, uncached=12, cached=38))
        text = jobs.telemetry(dict(kind="Research branch", usage=totals))
        self.assertIn("3 output", text)
        self.assertIn("12 uncached input", text)
        self.assertIn("38 cached input", text)

    def test_invalid_or_missing_windows(self):
        first = (630, 20, 5, 9)
        for events in ([], [first], [(720, 1, 0, 0)], [first, (750, 10, 6, 10)],
                       [first, (805, 25, 15, 12)], [first, (741, 23, 5, 8), (901, 25, 6, 13)],
                       [first, (800, 23, 7, 10), (750, 25, 8, 12)]):
            self.assertIsNone(session.recent_tokens(events, 1000))
        self.assertEqual(session.recent_tokens([first, (930, 20, 5, 9)], 1000)["output"], 0)

    @staticmethod
    def record(t, n):
        counts = dict(input_tokens=n*10, cached_input_tokens=n*8,
                      output_tokens=n*2, reasoning_output_tokens=n, total_tokens=n*12)
        stamp = datetime.fromtimestamp(t, timezone.utc).isoformat()
        return json.dumps(dict(type="event_msg", timestamp=stamp, payload=dict(
            type="token_count", info=dict(total_token_usage=counts, private="not exposed"))))

    def test_child_scope_tail_partial_writes_and_untrusted_paths(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        base = root / "sessions"
        base.mkdir()
        good = base / "test.jsonl"
        data = "\n".join([self.record(600, 1), self.record(750, 3), "{bad record",
                          self.record(920, 5), self.record(995, 8)])
        good.write_text(data)
        outside = root / "outside.jsonl"
        outside.write_text(data)
        link = base / "link.jsonl"
        link.symlink_to(outside)
        names = ["current", "closed", "archived", "other", "escape", "link", "missing"]
        with sqlite3.connect(root / "state_5.sqlite") as db:
            db.executescript("""
                CREATE TABLE threads (id, agent_path, archived, updated_at, rollout_path);
                CREATE TABLE thread_spawn_edges (parent_thread_id, child_thread_id, status);
            """)
            for name in names + ["unrequested"]:
                target = {"escape": outside, "link": link, "missing": base/"absent.jsonl"}.get(name, good)
                db.execute("INSERT INTO threads VALUES (?,?,?,?,?)",
                           (name, "/root/" + name, int(name == "archived"), 999, str(target)))
                db.execute("INSERT INTO thread_spawn_edges VALUES (?,?,?)",
                           ("else" if name == "other" else "parent", name,
                            "closed" if name == "closed" else "open"))
        db.close()
        usage = session.branch_tokens(names, root, "parent", 1000)
        self.assertEqual(usage, {"current": dict(seconds=300, sampled=920, output=8,
                                                uncached=8, cached=32)})
        self.assertEqual(session.branch_tokens(names, root, "", 1000), {})
        good.write_text(data + "\n")
        self.assertEqual(session.branch_tokens(names, root, "parent", 1000)["current"]["output"], 14)
        with patch.object(session, "TAIL_BYTES", 500):
            session._token_events.cache_clear()
            self.assertEqual(session.branch_tokens(names, root, "parent", 1000), {})
        session._token_events.cache_clear()


if __name__ == "__main__":
    unittest.main()
