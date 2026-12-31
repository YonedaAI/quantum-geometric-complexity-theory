#!/usr/bin/env python3
"""Recheck example certificates and compare the screen with the Lean decoder."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from research import observations as obs


def cases(limit):
    for n in range(limit + 1):
        for i in range(1 << n):
            word = f"{i:0{n}b}" if n else ""
            forks, result = obs.equations(word)
            if forks:
                for y, z in forks:
                    yield f"2|{word}|{y}|{z}\n"
            else:
                yield f"{result}|{word}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--length", default=13, type=int)
    args = parser.parse_args()
    if args.length < 0:
        parser.error("expected a nonnegative length")
    lake = os.environ.get("LAKE", "lake")

    def lean(*command):
        subprocess.run([lake, "env", "lean", *command], cwd=ROOT / "lean", check=True)

    with tempfile.TemporaryDirectory() as folder:
        output = Path(folder) / "Observed.lean"
        subprocess.run([sys.executable, "-B", "research/observations.py",
                        "research/observations.json", "--lean", output], cwd=ROOT, check=True)
        lean(output)
        data = Path(folder) / "cases.txt"
        with data.open("w") as stream:
            stream.writelines(cases(args.length))
        lean("--run", ROOT / "verification/CheckWords.lean", data)


if __name__ == "__main__":
    main()
