"""Regression checks for source-bound proof and web releases."""
from pathlib import Path
import json
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

from verification import compare, matrix, replay, supplement
from website import audit


class TestRelease(unittest.TestCase):
    def test_release_evidence(self):
        records = audit.receipts(replay.ROOT)
        self.assertEqual([r["cmd"] for r in records], ["make " + t for _, _, t in audit.RECORDS])
        self.assertEqual(records[-1]["count"], len(compare.TARGETS["extension"][0]))

    def test_imports_ignore_comments(self):
        with TemporaryDirectory() as td:
            src = Path(td) / "One.lean"
            src.write_text("module\n/- outer /- nested -/\nimport QGCT.False\n-/\n"
                           "public import QGCT.A -- note\nimport all QGCT.B\n"
                           "import /- the real dependency -/ QGCT.C\n"
                           "def t := \"\nimport QGCT.False\n\"\n")
            self.assertEqual(list(replay.local_imports(src)), ["QGCT.A", "QGCT.B", "QGCT.C"])
            self.assertEqual(matrix.imports(src), list(replay.local_imports(src)))

    def test_supplement_isolated(self):
        with TemporaryDirectory() as td:
            root = Path(td)
            lean, extra = root / "lean", root / "verification/supplement"
            (lean / "QGCT").mkdir(parents=True)
            extra.mkdir(parents=True)
            (extra / "Probe.lean").write_text("import QGCT.Widget\n")
            (lean / "QGCT/Widget.lean").write_text("theorem widget : True := trivial\n")
            (lean / "QGCT/Other.lean").touch()
            for f in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
                (lean / f).write_text("")
            def stage():
                with TemporaryDirectory() as tmp:
                    return supplement.stage(root, Path(tmp))
            original = stage()
            self.assertEqual(original["modules_excluding_root"], 2)
            (lean / "QGCT/Other.lean").write_text("-- outside\n")
            self.assertEqual(original, stage())
            (lean / "QGCT/Widget.lean").write_text("-- changed\n")
            self.assertNotEqual(original, stage())
            (lean / "QGCT/Widget.lean").write_text("theorem widget : True := trivial\n")
            self.assertEqual(original, stage())
            (extra / "Probe.lean").write_text("import QGCT.Widget\n-- revised\n")
            self.assertNotEqual(original, stage())
            (extra / "Other.lean").write_text("import QGCT.Widget\n")
            with TemporaryDirectory() as dest, self.assertRaisesRegex(ValueError, "Unreachable"):
                supplement.stage(root, Path(dest), "QGCT.Supplement.Probe")

    def test_audit_requires_release_evidence(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Makefile").touch()
            with self.assertRaisesRegex(ValueError, "Missing verification record"):
                audit.receipts(root)

    def test_independent_challenges(self):
        root = replay.ROOT / "verification/challenges"
        for target in (*compare.TARGETS, "volume"):
            compare.check_challenge(root / (target.capitalize() + ".lean"))
        with TemporaryDirectory() as td:
            f = Path(td) / "Probe.lean"
            for name in ("QGCT.Widget", "SatVolume", "QGCT", "Other.Solution"):
                f.write_text("module\nimport Mathlib\npublic import /- local -/ " + name + "\n")
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "upstream"):
                    compare.check_challenge(f)

    def test_extension_names_and_challenge(self):
        config = replay.ROOT / "verification/challenges/extension.json"
        spec = json.loads(config.read_text())
        compare.validate("extension", spec)
        self.assertEqual(spec["theorem_names"], compare.TARGETS["extension"][0])
        spec["theorem_names"].pop()
        with self.assertRaisesRegex(ValueError, "configuration"):
            compare.validate("extension", spec)

    def test_archived_dependency_binding(self):
        path = replay.ROOT / "verification/volume-receipt.json"
        report = json.loads(path.read_text())
        audit.match_metadata(report, matrix.archived_source(replay.ROOT))
        with TemporaryDirectory() as td:
            root = Path(td)
            v = root / "verification"
            v.mkdir()
            (root / "lean").symlink_to(replay.LEAN, target_is_directory=True)
            (v / "challenges").symlink_to(path.parent / "challenges", target_is_directory=True)
            index = v / "volume-upstream.json"
            index.write_bytes((path.parent / index.name).read_bytes())
            proof = v / "SatVolume.lean"
            proof.write_bytes((path.parent / proof.name).read_bytes() + b"\n-- changed\n")
            with self.assertRaisesRegex(ValueError, "source_sha256"):
                audit.match_metadata(report, matrix.archived_source(root))
            leaves = json.loads(index.read_text())
            leaves["SatVolume.lean"] = "0" * 64
            index.write_text(json.dumps(leaves))
            with self.assertRaisesRegex(ValueError, "upstream"):
                matrix.archived_source(root)

    def test_missing_receipt_stages_fail(self):
        data = dict(sandboxed=True, judgement="accepted", axioms=["propext"],
                    stages={k: "success" for k in ["resolve_dependencies", "build_report", "check_axioms"]},
                    kernels={k: "success" for k in replay.KERNELS})
        self.assertTrue(replay.accepted(data))
        del data["stages"]["check_axioms"]
        self.assertFalse(replay.accepted(data))
        data.update(theorems=compare.VOLUME[0], permitted_axioms=sorted(replay.STANDARD),
                    comparisons={"comparator": "success", "con-leche": "success"})
        self.assertFalse(compare.accepted(data, compare.VOLUME))

    def test_zip_revision_and_members(self):
        with TemporaryDirectory() as td:
            root = Path(td)
            path = root / "proof.zip"
            for extra in ("website/.env.local", "website/public/index.html", "website/out/index.html",
                          "website/generated/paper.json", ".work/tmp", "../tmp", "lean/.lake/a"):
                with self.subTest(extra=extra):
                    with ZipFile(path, "w") as z:
                        z.comment = b"branch"
                        z.writestr(audit.PREFIX + "/" + extra, "x")
                    with self.assertRaisesRegex(ValueError, "revision"):
                        audit.unpack(path, "other", root)
                    with self.assertRaisesRegex(ValueError, "archive member"):
                        audit.unpack(path, "branch", root)
