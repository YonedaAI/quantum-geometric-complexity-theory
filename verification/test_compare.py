"""Offline regression tests for the separate comparison claims."""
import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from verification import compare, matrix, replay


class TestStatements(unittest.TestCase):
    def test_comparison_slot_binds_solution_and_statement(self):
        first = {"source_sha256": "abc", "challenge_sha256": "123", "config_sha256": "def"}
        slot = compare.comparison_key("transfer", first)
        self.assertEqual(slot, compare.comparison_key("transfer", dict(reversed(first.items()))))
        for field in first:
            changed = {**first, field: "changed"}
            self.assertNotEqual(slot, compare.comparison_key("transfer", changed))
        self.assertNotEqual(slot, compare.comparison_key("separation", first))

    def fixture(self, key):
        return json.loads((compare.ROOT / "verification/challenges" / (key + ".json")).read_text())

    def result(self, key):
        success = {"judgement": "success"}
        report = {k: dict(success) for k in (
            "resolve_dependencies", "build_challenge", "export_challenge",
            "build_solution", "export_solution", "check_axioms")}
        report["config"] = self.fixture(key)
        report["compare_statements"] = {k: dict(success) for k in ("comparator", "con-leche")}
        report["kernel_reports"] = {k: dict(success) for k in replay.KERNELS}
        return {"sandboxed": True, "judgement": "accepted", "report": report}

    def test_first_run_in_an_unpacked_release(self):
        # No .work or .lake is shipped. The comparison must create its own space.
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            work = root / ".work"
            args = SimpleNamespace(source=root, target="transfer")
            def preflight(source, dest, target):
                self.assertEqual(source, root.resolve())
                self.assertTrue(dest.is_dir())
                self.assertEqual(dest.parent, work)
                self.assertEqual(target, "transfer")
                raise RuntimeError("comparison workspace reached")
            with patch.object(compare.worker, "WORK", work), patch.object(compare, "prepare", preflight):
                with self.assertRaisesRegex(RuntimeError, "workspace reached"):
                    compare.compare(args)
            self.assertEqual(list(work.iterdir()), [])

    def test_receipt_compares_sources_and_judgements_before_save(self):
        with tempfile.TemporaryDirectory() as temp:
            d = Path(temp)
            trusted = d / "verification/challenges"
            trusted.mkdir(parents=True)
            for name in ("Transfer.lean", "transfer.json"):
                (trusted / name).write_bytes((compare.ROOT / "verification/challenges" / name).read_bytes())
            lean = d / "lean"
            lean.mkdir()
            for name in ("QGCT.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                (lean / name).write_text("")
            dest = d / "fresh"
            dest.mkdir()
            meta = compare.prepare(d, dest, "transfer")
            args = SimpleNamespace(target="transfer", expect=None, save=d/"first.json")
            with patch.object(compare, "invoke", return_value=self.result("transfer")), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(compare.run_prepared(args, d, dest, meta), 0)
                args.expect, args.save = args.save, d/"new.json"
                self.assertEqual(compare.run_prepared(args, d, dest, meta), 0)
                receipt = json.loads(args.expect.read_text())
                args.save.unlink()
                for field, value in (("source_sha256","altered"), ("theorems",[]), ("kernels",{})):
                    args.expect.write_text(json.dumps({**receipt, field:value}))
                    with self.subTest(field=field), self.assertRaisesRegex(ValueError, "receipt"):
                        compare.run_prepared(args, d, dest, meta)
                    self.assertFalse(args.save.exists())

    def test_volume_specification_is_independent(self):
        data = self.result("volume")
        self.assertEqual(compare.history("volume", data)["judgement"], "accepted")
        with self.assertRaises(ValueError):
            compare.summarize("transfer", data)
        for other in ("transfer", "separation"):
            with self.assertRaises(ValueError):
                compare.history("volume", self.result(other))
        names = data["report"]["config"]["theorem_names"]
        for altered in (names[::-1], names[:-1], names + [names[0]]):
            with self.subTest(altered=altered), self.assertRaises(ValueError):
                data["report"]["config"]["theorem_names"] = altered
                compare.history("volume", data)

    def test_volume_axioms(self):
        rows = [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for n in compare.VOLUME[0]]
        good = "\n".join(rows)
        matrix.axiom_check(good)
        for bad in (good.replace("propext", "sorryAx", 1), good + "\n" + rows[0],
                    good.replace(compare.VOLUME[0][0], "Unexpected"), "\n".join(rows[1:]), ""):
            with self.subTest(report=bad), self.assertRaises(ValueError):
                matrix.axiom_check(bad)

    def test_volume_cold_install_and_reuse(self):
        with tempfile.TemporaryDirectory() as td:
            ref, cache = Path(td) / "source", Path(td) / "cache"
            (ref / "A").mkdir(parents=True)
            (ref / "A/B.lean").write_text("import Init\n")
            matrix.install_sources(ref, cache)
            target = cache / "A/B.lean"
            self.assertEqual(target.read_bytes(), (ref / "A/B.lean").read_bytes())
            mtime = target.stat().st_mtime_ns
            matrix.install_sources(ref, cache)
            self.assertEqual(target.stat().st_mtime_ns, mtime)
            target.write_text("import Changed\n")
            with self.assertRaises(SystemExit):
                matrix.same_sources(ref, cache)
            matrix.install_sources(ref, cache)
            (cache / "extra.lean").touch()
            with self.assertRaises(SystemExit):
                matrix.install_sources(ref, cache)

    def test_different_claims(self):
        for target, other in (("transfer", "separation"), ("separation", "transfer")):
            data = self.result(target)
            self.assertEqual(compare.summarize(target, data)["judgement"], "accepted")
            with self.assertRaises(ValueError):
                compare.summarize(other, data)

    def test_reject_incomplete_replay(self):
        for category, name in (("kernel_reports", "con-ron"), ("compare_statements", "con-leche")):
            data = self.result("transfer")
            del data["report"][category][name]
            with self.assertRaises(ValueError):
                compare.summarize("transfer", data)
        for key in ("build_challenge", "check_axioms", "export_solution"):
            data = self.result("transfer")
            data["report"][key]["judgement"] = "failure"
            with self.assertRaises(ValueError):
                compare.summarize("transfer", data)

    def test_reject_missing_or_extra_trust(self):
        data = self.result("separation")
        data["report"]["config"]["permitted_axioms"].append("untrusted")
        with self.assertRaises(ValueError):
            compare.summarize("separation", data)
        data = self.result("transfer")
        data["sandboxed"] = False
        with self.assertRaises(ValueError):
            compare.summarize("transfer", data)

    def test_old_dashboard_check_is_not_current_evidence(self):
        for previous in compare.HISTORICAL_TRANSFERS:
            with self.subTest(previous=previous):
                data = self.result("transfer")
                data["report"]["config"]["theorem_names"] = list(previous)
                old = compare.history("transfer", data)
                self.assertTrue(old["previous_specification"])
                self.assertEqual(old["theorems"], previous)
                with self.assertRaises(ValueError):
                    compare.summarize("transfer", data)
                data["report"]["kernel_reports"].pop("con-ron")
                with self.assertRaises(ValueError):
                    compare.history("transfer", data)
        current = compare.TARGETS["transfer"][0]
        # Omission of a final statement can recreate a real historical version.
        # No omitted statement may pass the current proof check.
        for idx in range(len(current)):
            with self.subTest(removed=current[idx]):
                data = self.result("transfer")
                names = data["report"]["config"]["theorem_names"]
                names.pop(idx)
                with self.assertRaises(ValueError):
                    compare.summarize("transfer", data)
                if names in compare.HISTORICAL_TRANSFERS:
                    self.assertTrue(compare.history("transfer", data)["previous_specification"])
                else:
                    with self.assertRaises(ValueError):
                        compare.history("transfer", data)
        for invalid in (current[::-1], current + [current[-1]]):
            data = self.result("transfer")
            data["report"]["config"]["theorem_names"] = invalid
            with self.assertRaises(ValueError):
                compare.history("transfer", data)

    def test_fresh_source_tree(self):
        with tempfile.TemporaryDirectory() as td:
            root, dest = Path(td) / "source", Path(td) / "fresh"
            dest.mkdir()
            lean = root / "lean"
            (lean / ".lake").mkdir(parents=True)
            (lean / "QGCT").mkdir()
            (lean / "QGCT.lean").write_text("import QGCT.Trial\n")
            (lean / "QGCT/Trial.lean").write_text("theorem trial : True := trivial\n")
            (lean / ".lake/old").write_text("unused")
            for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
                (lean / name).write_text("")
            (root / "verification").mkdir()
            (root / "verification/challenges").symlink_to(compare.ROOT / "verification/challenges")
            metadata = compare.prepare(root, dest, "transfer")
            self.assertEqual(replay.source(lean)["source_sha256"], metadata["source_sha256"])
            self.assertFalse((dest / ".lake").exists())
            self.assertTrue((dest / "Challenge.lean").exists())
            self.assertNotIn("import QGCT", (dest / "Challenge.lean").read_text())
            self.assertFalse((dest / "QGCT/Challenge.lean").exists())
