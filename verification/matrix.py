"""Build the optional tensor-volume comparison from CSLib Frontier's pinned sources.

This build shares only the installed upstream packages. Its own objects live under
.work/matrix/.lake/build, outside the proof library and the paper source archive.
"""
import argparse
import importlib.util
import hashlib
import re
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

if __package__:
    from . import compare, worker
else:
    import compare
    import worker

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PACKAGES = LEAN / ".lake/packages"
FRONTIER = PACKAGES / "cslib-frontier"
COMPARISON = FRONTIER / "comparisons/MatrixExponent"
WORK = ROOT / ".work/matrix"
PIN = "3344da59991ed94f9ba711217b29c1d760badfa6"

DIGEST = "bb045ef0db8b5692709a43b2d5dc2c8f9809db3ae6197b38586a3c5c2e78cabb"

# In Lean 4.38, NNReal uses Nonneg.mk. Coercion to the reals is still injective.
PROOF_EDITS = (
    ("TensorSpectrum/Multiplicative/Character.lean", 4,
     "apply Subtype.ext; exact map_", "apply NNReal.coe_injective; exact map_"),
    ("MatrixExponent/Spectrum/Comparison.lean", 1,
     "hne (Subtype.ext heq)", "hne (NNReal.coe_injective heq)"),
    ("MatrixExponent/Prices/Space.lean", 4,
     "Subtype.ext (", "NNReal.coe_injective ("),
    ("MatrixExponent/Prices/Fields.lean", 4,
     "Subtype.ext (", "NNReal.coe_injective ("),
)


def compatibility(source, *, undo=False):
    """Adjust proof terms after source verification, or undo them in a private copy."""
    for relative, count, before, after in (reversed(PROOF_EDITS) if undo else PROOF_EDITS):
        if undo:
            before, after = after, before
        path = source / "OAI/LinearAlgebra" / relative
        data = path.read_bytes()
        if data.count(before.encode()) != count:
            raise SystemExit(f"Unexpected proof in {relative}")
        path.write_bytes(data.replace(before.encode(), after.encode()))


def same_sources(reference, retained):
    """Compare both the Lean module inventory and each file's full contents."""
    expected = {p.relative_to(reference) for p in reference.rglob("*.lean")}
    actual = {p.relative_to(retained) for p in retained.rglob("*.lean")}
    if expected != actual:
        raise SystemExit(f"Unexpected module inventory under {retained}")
    for name in expected:
        if (reference / name).read_bytes() != (retained / name).read_bytes():
            raise SystemExit(f"Retained proof mismatch in {retained / name}")


def install_sources(reference, retained):
    """Check complete cached contents, including when the download fills an empty cache."""
    for p in reference.rglob("*.lean"):
        dest = retained / p.relative_to(reference)
        dest.parent.mkdir(exist_ok=True, parents=True)
        if not dest.is_file() or dest.read_bytes() != p.read_bytes():
            # Keep the reference intact until the final inventory and byte comparison.
            shutil.copyfile(p, dest)
    same_sources(reference, retained)


def check_retained(proof):
    """Recover the original bytes in a temporary copy and verify the entire round trip."""
    source = WORK / "source"
    same_sources(COMPARISON, WORK / "MatrixExponent")
    deps = WORK / ".lake/packages"
    if not deps.is_symlink() or deps.resolve() != PACKAGES.resolve():
        raise SystemExit("Unexpected dependency directory")
    for name in ("lean-toolchain", "lake-manifest.json"):
        if (WORK / name).read_bytes() != (LEAN / name).read_bytes():
            raise SystemExit(f"Retained environment mismatch in {name}")
    with tempfile.TemporaryDirectory(dir=source) as temp:
        raw, replayed = Path(temp) / "raw", Path(temp) / "replayed"
        shutil.copytree(source / "OAI", raw / "OAI")
        compatibility(raw, undo=True)
        subprocess.run(["git", "apply", "--reverse", "--directory", str(raw.relative_to(ROOT)),
                        str(COMPARISON / "toolchain.patch")], cwd=ROOT, check=True)
        proof.prepare(lambda p: (raw / p).read_bytes(), replayed)
        compatibility(replayed)
        same_sources(replayed / "OAI", source / "OAI")
    print("Verified retained sources against original closure", proof.DIGEST, flush=True)


def frontier_inventory():
    relative = COMPARISON.relative_to(FRONTIER)
    files = subprocess.check_output(
        ["git", "ls-tree", "-rz", "--name-only", "HEAD", "--", str(relative)],
        cwd=FRONTIER).split(b"\0")
    tracked = {Path(os.fsdecode(f)) for f in files if f.endswith(b".lean")}
    actual = {p.relative_to(FRONTIER) for p in COMPARISON.rglob("*.lean")}
    if not tracked or actual != tracked:
        raise SystemExit("Frontier comparison files differ from the git tree")


def imports(path):
    return list(compare.replay.local_imports(path))


def axiom_check(log):
    """Reject incomplete or nonstandard reports even in the fast path."""
    found = re.findall(r"^'([^'\n]+)' depends on axioms:\s*\[([^]]*)\]", log, re.M)
    reports = {name: {s.strip() for s in values.split(",")} for name, values in found}
    if set(reports) != set(compare.VOLUME[0]) or len(reports) != len(found):
        raise ValueError("Incomplete or repeated axiom report")
    for name, axioms in reports.items():
        if not axioms <= compare.replay.STANDARD:
            raise ValueError(f"Unapproved axiom in {name}")


def stage(source, *, reuse=False):
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    pin = next(p["rev"] for p in manifest["packages"] if p["name"].strip("«»") == "cslib-frontier")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=FRONTIER, text=True)
    if revision.strip() != pin:
        raise SystemExit("Build the pinned Frontier checkout first")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "comparisons/MatrixExponent"],
                   cwd=FRONTIER, check=True)
    frontier_inventory()
    spec = importlib.util.spec_from_file_location("frontier_check", COMPARISON / "check.py")
    proof = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(proof)
    if proof.REV != PIN or proof.DIGEST != DIGEST:
        raise SystemExit("Unexpected external source pin")
    proof.ROOT = ROOT
    if reuse:
        check_retained(proof)
        if (WORK / 'lakefile.toml').read_text() != project_config():
            raise SystemExit('Retained Lake configuration differs from source')
        return
    print("Collecting pinned sources from openai/math", PIN, flush=True)
    read = (lambda p: (source / "lean" / p).read_bytes()) if source else proof.fetch()
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        tmp = Path(tmp)
        proof.prepare(read, tmp)
        compatibility(tmp)
        print("Verified original closure", proof.DIGEST, "and applied proof patches", flush=True)
        install_sources(tmp / "OAI", WORK / "source/OAI")
    for f in ("lean-toolchain", "lake-manifest.json"):
        shutil.copyfile(LEAN / f, WORK / f)
    (WORK / ".lake").mkdir(exist_ok=True)
    deps = WORK / ".lake/packages"
    if not deps.exists():
        deps.symlink_to(PACKAGES, target_is_directory=True)
    if not deps.is_symlink() or deps.resolve() != PACKAGES.resolve():
        raise SystemExit("Unexpected dependency directory")
    shutil.copytree(COMPARISON, WORK / "MatrixExponent", dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns("*.md", "*.py", "*.patch", "__pycache__"))
    same_sources(COMPARISON, WORK / "MatrixExponent")
    (WORK / "lakefile.toml").write_text(project_config())


def qgct_sources(root):
    """Gather precisely the local imports of the external solution."""
    todo = [("SatVolume.lean", root / "verification/SatVolume.lean")]
    seen = set()
    while todo:
        relative, path = todo.pop()
        if relative in seen:
            continue
        seen.add(relative)
        yield relative, path
        for name in imports(path):
            local = name.replace(".", "/") + ".lean"
            todo.append((local, root / "lean" / local))


def local_files(root):
    yield from qgct_sources(root)
    for name in ("lean-toolchain", "lake-manifest.json"):
        yield name, root / "lean" / name


def upstream_files():
    for top in ("source/OAI", "MatrixExponent"):
        for path in (WORK / top).rglob("*.lean"):
            yield path.relative_to(WORK).as_posix(), path


def project_files():
    yield from local_files(ROOT)
    yield from upstream_files()


def upstream_index():
    """The adjusted dependency leaves in the source digest, for offline archive checks."""
    return {name: hashlib.sha256(path.read_bytes()).hexdigest()
            for name, path in upstream_files()}


def project_config(default="MatrixExponent.Tagged", root=ROOT):
    """Generate both Lake configurations from the package pins in the repository."""
    config = (root / "lean/lakefile.toml").read_text()
    library = '[[lean_lib]]\nname = "QGCT"'
    target = 'defaultTargets = ["QGCT"]'
    if config.count(target) != 1 or not config.rstrip().endswith(library):
        raise ValueError("Expected the pinned QGCT Lake configuration")
    config = config.rstrip()[:-len(library)]
    return config.replace(target, f'defaultTargets = ["{default}"]') + '''
[[lean_lib]]
name = "OAI"
srcDir = "source"
allowNonModules = true
leanOptions = {weak.linter.mathlibStandardSet = false}

[[lean_lib]]
name = "MatrixExponent"
allowNonModules = true
leanOptions = {warningAsError = true}
'''


def archived_source(root):
    """Recompute the digest without fetching or executing any external code.

    Only the 3rd-party entries may come from this index. The local SAT proof,
    its import closure, and all pins and challenges are read from the archive.
    A fresh proof check always hashes real source files via comparison_source.
    """
    leaves = json.loads((root / "verification/volume-upstream.json").read_text())
    for name, digest in leaves.items():
        if (not name.startswith(("source/OAI/", "MatrixExponent/"))
                or not name.endswith(".lean") or ".." in Path(name).parts
                or not re.fullmatch("[0-9a-f]{64}", digest)):
            raise ValueError("Invalid upstream proof entry")
    for name, path in local_files(root):
        if path.is_symlink() or name in leaves:
            raise ValueError("Invalid local proof entry")
        leaves[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    return _metadata(root, leaves)


def comparison_source(dest=None):
    """Hash the actual solutions and pins independently of the two trusted files."""
    leaves = {}
    for relative, src in project_files():
        if src.is_symlink() or relative in leaves:
            raise ValueError("Symlink or duplicate source entry")
        data = src.read_bytes()
        leaves[relative] = hashlib.sha256(data).hexdigest()
        if dest:
            out = dest / relative
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(data)
    return _metadata(ROOT, leaves, dest)


def _metadata(root, leaves, dest=None):
    digest = hashlib.sha256()
    for name in sorted(leaves):
        digest.update(name.encode() + b"\0" + bytes.fromhex(leaves[name]))
    trusted = root / "verification/challenges"
    config = (trusted / "volume.json").read_bytes()
    compare._validate_config("volume", json.loads(config), compare.VOLUME)
    compare.check_challenge(trusted / "Volume.lean")
    spec = (trusted / "Volume.lean").read_bytes()
    lake = project_config("SatVolume", root) + '''
[[lean_lib]]
name = "QGCT"

[[lean_lib]]
name = "SatVolume"
allowNonModules = true

[[lean_lib]]
name = "Challenge"
'''
    if dest:
        if (dest / ".lake").exists():
            raise ValueError("Expected an empty build directory")
        (dest / "Challenge.lean").write_bytes(spec)
        compare.check_challenge(dest / "Challenge.lean")
        (dest / "comparator.json").write_bytes(config)
        (dest / "lakefile.toml").write_text(lake)
    return {"source_sha256": digest.hexdigest(),
            "openai_rev": PIN, "openai_sources_sha256": DIGEST,
            "toolchain": (root / "lean/lean-toolchain").read_text().strip(),
            "solution_modules": sum(rel.endswith(".lean") for rel in leaves),
            "challenge_sha256": hashlib.sha256(spec).hexdigest(),
            "config_sha256": hashlib.sha256(config).hexdigest(),
            "comparator_lakefile_sha256": hashlib.sha256(lake.encode()).hexdigest()}


def check_volume(args):
    args.target = "volume"
    with tempfile.TemporaryDirectory(prefix="volume-", dir=worker.WORK) as tmp:
        dest = Path(tmp)
        metadata = comparison_source(dest)
        with worker.replay_slot(compare.comparison_key(args.target, metadata)):
            result = compare.invoke(args, dest, metadata)
    receipt = {**metadata, **compare._checked_result(args.target, result, compare.VOLUME)}
    if comparison_source() != metadata:
        raise ValueError("Source or specification changed during comparison")
    data = json.dumps(receipt, sort_keys=True, indent=2) + "\n"
    if args.expect and json.loads(args.expect.read_text()) != receipt:
        raise ValueError("This receipt records a different source tree or judgement")
    if args.save:
        args.save.write_text(data)
    print(data, end="")


def build(env):
    """Incremental proof check. A clean comparison has its own entry point."""
    with worker.build_slot(WORK):
        subprocess.run(["lake", "build", "MatrixExponent.Distinctness"], cwd=WORK, env=env, check=True)
        direct = imports(ROOT / "verification/SatVolume.lean")
        if not direct:
            raise ValueError("Missing local dependencies")
        subprocess.run(["lake", "build", *direct], cwd=LEAN, env=env, check=True)
        proc = subprocess.run(["lake", "env", "sh", "-ec",
                               'export LEAN_PATH="$1:$LEAN_PATH"; exec lean ../verification/SatVolume.lean',
                               "sh", str(WORK / ".lake/build/lib/lean")], cwd=LEAN, env=env,
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout, end="")
        proc.check_returncode()
        axiom_check(proc.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--source", type=Path, help="local checkout at " + PIN)
    inputs.add_argument("--reuse", action="store_true", help="recheck retained sources offline")
    parser.add_argument("--compare", action="store_true", help="run Lake's clean paranoid comparator")
    parser.add_argument("--track", action="store_true", help="list the comparison on the dashboard")
    parser.add_argument("--save", type=Path, help="write a receipt only after successful comparison")
    parser.add_argument("--expect", type=Path, help="require a matching comparison receipt")
    parser.add_argument("--report", type=Path, help="save the raw comparison report locally")
    parser.add_argument("--index", type=Path, help="record dependency digests for offline checks")
    args = parser.parse_args()
    if not args.compare and any((args.track, args.save, args.expect, args.report)):
        parser.error("--track, --save, --expect and --report require --compare")
    with worker.exclusive("stage-matrix"):
        WORK.mkdir(parents=True, exist_ok=True)
        stage(args.source, reuse=args.reuse)
        if args.index:
            index = json.dumps(upstream_index(), indent=2, sort_keys=True) + "\n"
            args.index.write_text(index)
        if args.compare:
            check_volume(args)
        elif not args.index:
            build(dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "5")))


if __name__ == "__main__":
    main()
