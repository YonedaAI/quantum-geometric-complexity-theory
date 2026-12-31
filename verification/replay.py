#!/usr/bin/env python3
"""Run the four bundled checkers in Lake's sandbox and record a source-bound receipt."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

if __package__:
    from .worker import build_slot, replay_slot
else:
    from worker import build_slot, replay_slot

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
KERNELS = {"Lean default", "Lean paranoid", "con-ron", "con-leche"}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def summary(data):
    """Return only checker judgements. No process output is exposed."""
    report = data["report"]
    ax = report["check_axioms"]
    line = ax["output"]["str"]["string"].strip()
    if not line.startswith("Uses axioms: "):
        raise ValueError("unrecognized axiom report")
    axioms = sorted(part.strip() for part in line.split(": ", 1)[1].split(","))
    checks = {name: value["judgement"] for name, value in report["kernel_reports"].items()}
    stages = {stage: report[stage]["judgement"] for stage in
              ("resolve_dependencies", "build_report", "check_axioms")}
    return {"lake_report_version": data["version"], "sandboxed": data["sandboxed"],
            "judgement": data["judgement"], "stages": stages, "kernels": checks, "axioms": axioms}


def accepted(report):
    return (report["sandboxed"] is True and report["judgement"] == "accepted"
            and set(report["kernels"]) == KERNELS
            and set(report["kernels"].values()) == {"success"}
            and set(report["stages"]) == {"resolve_dependencies", "build_report", "check_axioms"}
            and set(report["stages"].values()) == {"success"}
            and set(report["axioms"]) <= STANDARD)


def imports(path):
    """Read single-line imports from a Lean module header, skipping nested comments."""
    depth = 0
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = ""
        while raw:
            token = re.search(r"/-|-/" if depth else r"/-|--", raw)
            if not token:
                if not depth:
                    line += raw
                break
            if not depth:
                line += raw[:token.start()] + " "
            if token[0] == "--":
                break
            depth += 1 if token[0] == "/-" else -1
            raw = raw[token.end():]
        line = line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        header = re.fullmatch(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(\S+)", line)
        if not header:
            if re.match(r"(?:(?:public|meta)\s+)*import\b", line):
                raise ValueError(f"Unsupported import in {path}: {line}")
            break
        yield header[1]


def local_imports(path):
    for name in imports(path):
        if name == "QGCT" or name.startswith("QGCT."):
            if not re.fullmatch(r"QGCT(?:\.\w+)*", name):
                raise ValueError(f"Unsupported local module name in {path}")
            yield name


def source(lean):
    """Require every project module to be reachable from the umbrella import."""
    modules = {p.relative_to(lean).with_suffix("").as_posix().replace("/", "."): p
               for p in sorted((lean / "QGCT").rglob("*.lean"))}
    modules["QGCT"] = lean / "QGCT.lean"
    todo, seen = ["QGCT"], set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(local_imports(modules[name]))
    if seen != set(modules):
        raise ValueError("unreachable local modules: " + ", ".join(sorted(set(modules) - seen)))
    files = [*modules.values(), lean / "lakefile.toml", lean / "lake-manifest.json",
             lean / "lean-toolchain"]
    digest = hashlib.sha256()
    for path in sorted(files):
        if path.is_symlink():
            raise ValueError("source file is a symbolic link")
        digest.update(path.relative_to(lean).as_posix().encode() + b"\x00")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return {"modules_excluding_root": len(seen) - 1,
            "toolchain": (lean / "lean-toolchain").read_text().strip(),
            "source_sha256": digest.hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, help="also write the verified JSON receipt")
    parser.add_argument("--compare", type=Path, help="require matching receipt after a fresh replay")
    args = parser.parse_args()
    with replay_slot("working-tree"), build_slot(LEAN):
        return verify(args)


def verify(args):
    before = source(LEAN)
    proc = subprocess.run(["lake", "check", "--paranoid", "--json"], cwd=LEAN,
                          stdout=subprocess.PIPE, text=True)
    if proc.returncode:
        sys.stderr.write(proc.stdout)
        return proc.returncode
    receipt = {**before, **summary(json.loads(proc.stdout))}
    if not accepted(receipt) or source(LEAN) != before:
        raise ValueError("replay failed validation or sources changed during checking")
    result = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    print(result, end="")
    if args.compare and json.loads(args.compare.read_text()) != receipt:
        raise ValueError("a different source snapshot or checker result was recorded")
    if args.save:
        args.save.write_text(result)
    return 0


if __name__ == "__main__":
    sys.exit(main())
