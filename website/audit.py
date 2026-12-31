"""Validate a reader release against the sources in its actual Git archive."""
import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tempfile
from zipfile import ZipFile

from verification import compare, matrix, replay

PREFIX = "yoneda-qgct"
REQUIRED = {
    "Makefile", "README.md", "lean/QGCT.lean", "lean/lakefile.toml", "lean/lean-toolchain",
    "lean/lake-manifest.json", "paper/main.pdf", "paper/main.tex", "website/package.json",
    "verification/compare.py", "verification/replay.py", "verification/worker.py",
    "verification/supplement.py", "verification/matrix.py", "verification/SatVolume.lean",
    "verification/BlockExamples.lean", "verification/block_examples.py",
    "verification/test_witnesses.py", "verification/test_release.py", "website/audit.py",
    "verification/challenges/Transfer.lean", "verification/challenges/transfer.json",
    "verification/challenges/Volume.lean", "verification/challenges/volume.json",
    "verification/challenges/Extension.lean", "verification/challenges/extension.json",
    "verification/challenges/Separation.lean", "verification/challenges/separation.json",
}
FORBIDDEN = {".work", ".lake", ".git", ".vercel", "node_modules", "__pycache__", "auth.json"}
RECORDS = (
    ("receipt", "Library replay", "verify"),
    ("transfer-receipt", "Transfer statements", "compare-verify"),
    ("volume-receipt", "SAT bounds", "matrix-verify"),
    ("extension-receipt", "Revised statements", "supplement-verify"),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unpack(bundle, revision, folder):
    with ZipFile(bundle) as z:
        require(z.comment.decode("ascii") == revision, "Wrong archive revision")
        files = set()
        for entry in z.infolist():
            name = entry.filename
            parts = PurePosixPath(name).parts
            require(parts and parts[0] == PREFIX and "\\" not in name
                    and "/".join(parts) + ("/" if entry.is_dir() else "") == name
                    and ".." not in parts and not stat.S_ISLNK(entry.external_attr >> 16)
                    and FORBIDDEN.isdisjoint(parts) and not any(p.startswith(".env") for p in parts)
                    and not (len(parts) > 2 and parts[1] == "website"
                             and parts[2] in {"public", "generated", ".next", "out"}),
                    "Unexpected archive member " + name)
            if not entry.is_dir():
                path = "/".join(parts[1:])
                require(path and path not in files, "Empty or repeated path " + path)
                files.add(path)
        missing = REQUIRED - files
        require(not missing, "Missing archive files " + str(sorted(missing)))
        z.extractall(folder)
    return folder / PREFIX


def match_metadata(report, expected):
    missing = [name for name, value in expected.items() if report.get(name) != value]
    require(not missing, "Receipt differs from source at " + str(missing))


def checked(root, key, report):
    kind = key.split("-")[0]
    if kind == "receipt":
        meta = replay.source(root / "lean")
        match_metadata(report, meta)
        require(replay.accepted(report), "Rejected kernel check")
        return {"count": meta["modules_excluding_root"] + 1, "axioms": report["axioms"]}
    if kind == "volume":
        meta = matrix.archived_source(root)
        spec = compare.VOLUME
    else:
        with tempfile.TemporaryDirectory() as temp:
            meta = compare.prepare(root, Path(temp), kind)
        spec = compare.TARGETS[kind]
    match_metadata(report, meta)
    require(compare.accepted(report, spec), "Rejected statement comparison")
    return {"count": len(spec[0]), "permittedAxioms": report["permitted_axioms"]}


def receipts(root):
    build = (root / "Makefile").read_text()
    records = []
    for name, label, target in RECORDS:
        path = root / "verification" / (name + ".json")
        require(path.is_file(), "Missing verification record " + name)
        require(re.search("^" + re.escape(target) + ":", build, re.M),
                "Missing verification target " + target)
        raw = path.read_bytes()
        record = json.loads(raw)
        info = checked(root, name, record)
        records.append({**info, "source": record["source_sha256"], "cmd": "make " + target,
                        "label": label, "sha256": sha256(raw).hexdigest(),
                        "href": "/" + path.relative_to(root).as_posix()})
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("revision")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    require(re.fullmatch(r"[a-f0-9]{40}", args.revision), "Expected a full source revision")
    paths = ["lean", "verification", "Makefile", "jobs.py", "jobs.html", "paper", "website",
             "research/observations.py", "research/observations.json", "research/screen.py",
             "README.md", ".gitignore"]
    subprocess.run(["git", "diff", "--quiet", args.revision, head, "--", *paths], check=True)
    status = subprocess.check_output(["git", "status", "--porcelain", "--", *paths], text=True)
    require(not status, "Commit publication changes before exporting the website")
    with tempfile.TemporaryDirectory() as tmp:
        root = unpack(args.archive, args.revision, Path(tmp))
        records = receipts(root)
        require((root / "paper/main.pdf").read_bytes() == Path("paper/main.pdf").read_bytes(),
                "Release contains a different PDF")
        if args.out:
            book, = json.loads((args.out / "papers.json").read_text())
            require(book["revision"] == args.revision and records == book["receipts"], "Stale release records")
            require((args.out / book["pdf"].lstrip("/")).read_bytes() ==
                    (root / "paper/main.pdf").read_bytes(), "Different PDF in archive")
            names = set(book["leanFiles"])
            require(names == {f.name for f in (args.out / "lean").glob("*.lean")},
                    "Stale or missing Lean download")
            for name, src in book["leanFiles"].items():
                require((args.out / "lean" / name).read_bytes() == (root / src).read_bytes(),
                        "Source download differs from archive " + name)
            for item in records:
                relative = item["href"].lstrip("/")
                require((args.out / relative).read_bytes() == (root / relative).read_bytes(),
                        "Report differs from archive " + relative)
    print(json.dumps(records))


if __name__ == "__main__":
    main()
