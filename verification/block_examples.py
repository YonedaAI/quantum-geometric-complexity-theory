"""Run the additional examples inside Lake's environment, with a temporary import."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main():
    here = Path(__file__).resolve().parent
    source = here / "supplement"
    with TemporaryDirectory(prefix="qgct-example-") as tmp:
        subprocess.run(["lean", "-R", source, "-o", Path(tmp) / "Five.olean", source / "Five.lean"],
                       check=True)
        env = {**os.environ, "LEAN_PATH": tmp + os.pathsep + os.environ["LEAN_PATH"]}
        subprocess.run(["lean", here / "BlockExamples.lean"], env=env, check=True)


if __name__ == "__main__":
    main()
