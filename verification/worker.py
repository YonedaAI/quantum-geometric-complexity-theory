"""Record one local job, including evidence when the calling chat goes away."""
import argparse
from contextlib import contextmanager, nullcontext
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
KEY = re.compile(r"[A-Za-z0-9_-]{1,100}")


def output_limit(log):
    """Only an explicit CLI error is eligible for a shorter, read-only retry."""
    return re.search(r"(?im)^API Error: Claude's response exceeded the "
                     r"([0-9][0-9,]{0,11}) output token maximum\b", log)


DECODE_FAILURE = ("ERROR: stream disconnected before completion: Transport error: "
                  "network error: error decoding response body")
DECODE_REASON = "Network error while decoding the response"


def failure_reason(tail):
    """Return fixed labels, never echo model input or diagnostics into the UI."""
    lower = tail.lower()
    if "[agy] print timeout" in lower:
        return "Review timed out"
    if "request blocked" in lower:
        return "Request blocked by service"
    if "stop_reason" in lower and "refusal" in lower:
        return "Provider declined"
    if "rate_limit" in lower or "rate limit" in lower:
        return "Provider rate limit"
    if "unauthorized" in lower or "authentication_error" in lower:
        return "Authentication required"
    if DECODE_FAILURE in tail.splitlines():
        return DECODE_REASON
    if "stream disconnected before completion" in lower:
        return "Stream interrupted"
    if match := output_limit(tail):
        return f"Output limit reached ({int(match[1].replace(',', '')):,} tokens)"
    if "max_output_tokens" in lower:
        return "Output limit reached"
    if "could not start worker" in lower:
        return "Could not start worker"
    if "error: build failed" in lower:
        return "Build needs correction"
    return "Needs attention"


def save(target, job):
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=target.parent, delete=False) as stream:
        json.dump(job, stream, ensure_ascii=False)
    os.replace(stream.name, target)


def processes():
    result = {}
    for line in subprocess.check_output(["ps", "-axo", "pid=,comm="], text=True).splitlines():
        parts = line.split(None, 1)
        if len(parts) == 2:
            result[int(parts[0])] = Path(parts[1]).name
    return result


@contextmanager
def exclusive(name):
    if not KEY.fullmatch(name):
        raise ValueError("Invalid job key")
    locks = WORK / "locks"
    locks.mkdir(parents=True, exist_ok=True)
    with (locks / name).open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("Already running " + name)
        yield WORK / "jobs" / (name + ".json")


@contextmanager
def replay_slot(key):
    """Serialize expensive kernel replays, including direct receipt checks.

    Reserve the key first so a second request for the same revision cannot
    queue another copy. Other revisions wait without starting Lake. The OS
    releases the locks when the caller exits, including after a crash.
    """
    with exclusive("slot-" + key):
        with (WORK / "locks" / ".kernel-replay").open("a") as slot:
            try:
                fcntl.flock(slot, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                print(f"Queued {key}, waiting for local kernel replay", file=sys.stderr, flush=True)
                fcntl.flock(slot, fcntl.LOCK_EX)
            yield


MIN_PARALLEL_FREE = 100 * 1024**3


@contextmanager
def build_slot(root):
    """Prevent concurrent Lake work below the project disk reserve.

    A serial build can still run on a smaller machine. No shared directory is
    ever removed to obtain space. The orchestrator checks ownership first.
    """
    locks = WORK / "locks"
    locks.mkdir(parents=True, exist_ok=True)
    with (locks / ".builds").open("a") as lock:
        free = shutil.disk_usage(root).free
        mode = fcntl.LOCK_SH if free >= MIN_PARALLEL_FREE else fcntl.LOCK_EX
        try:
            fcntl.flock(lock, mode | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("Parallel build paused for disk cleanup or a serial build") from None
        if mode == fcntl.LOCK_EX and any(
                tool in {"lake", "lean", "leanchecker-paranoid", "leanexport"}
                for tool in processes().values()):
            raise SystemExit(f"Parallel build paused for cleanup ({free // 1024**3} GiB free)")
        yield free


def archive(target, name, previous):
    """Keep the old evidence in a separate directory before replacing this attempt."""
    dest = WORK / "checkpoints" / "history" / name / str(previous.get("start", 0))
    dest.mkdir(parents=True, exist_ok=True)
    for p in [target, WORK / "logs" / (name + ".log"), WORK / "logs" / (name + ".err"),
              WORK / "results" / (name + ".json"),
              WORK / "codex" / (name + ".md"), WORK / "claude" / (name + ".json")]:
        if p.is_file():
            shutil.copy2(p, dest / (p.parent.name + p.suffix))
            if p.parent.name in {"results", "codex", "claude"}:
                p.unlink()


def run(name, label, provider, model, effort, cmd, *, cwd=ROOT, previous="", attempt=None,
        env=None, recovery_of=None, worktree=None, build_dir=None, build_owner=None,
        separate_stderr=False):
    building = provider == "lean"
    slot = build_slot(cwd) if building else nullcontext()
    with exclusive(name) as target, slot as free:
        if recovery_of is not None:
            # Check again under the job lock. A competing recovery may have already run.
            if not target.exists() or json.loads(target.read_text()) != recovery_of:
                raise ValueError("Job changed since recovery was requested")
        if target.exists():
            old = json.loads(target.read_text())
            if old["label"] != label or old["provider"] != provider:
                raise ValueError("Already used for another job: " + name)
            if "exit" not in old and old.get("pid") in processes():
                raise SystemExit("Still running " + name)
            if provider in ("codex", "claude", "agy") and (old.get("exit") == 0 or not previous):
                raise ValueError("Use a fresh research note ID or supply a recovery reason")
            attempt = max(attempt or 1, old.get("attempt", 1) + 1)
            archive(target, name, old)
        log = Path("logs") / (name + ".log")
        (WORK / log).parent.mkdir(parents=True, exist_ok=True)
        job = dict(name=name, label=label, provider=provider, model=model, effort=effort,
                   previous=previous, attempt=attempt or 1, log=str(log), start=time.time(),
                   pid=os.getpid(), executable=processes()[os.getpid()])
        job["worktree"] = str(worktree or (ROOT if cwd == ROOT / "lean" else cwd))
        job["build_dir"] = str(build_dir or cwd / ".lake") if building else None
        job["build_owner"] = build_owner or ("shared" if building else "none")
        if free is not None:
            job["free_bytes_before_build"] = free
        # Keep machine-readable reports intact if Lake emits diagnostics on stderr.
        if separate_stderr:
            job["stderr"] = str(log.with_suffix(".err"))
        errors = (WORK / job["stderr"]).open("w") if separate_stderr else nullcontext(subprocess.STDOUT)
        with errors as err, (WORK / log).open("w") as stream:
            save(target, job)
            try:
                child = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL,
                                         stdout=stream, stderr=err, env=env)
                job["child"] = child.pid
                save(target, job)
                code = child.wait()
            except OSError as error:
                print("Could not start worker:", error, file=err if separate_stderr else stream)
                job["detail"] = "Could not start worker"
                code = 127
            except KeyboardInterrupt:
                job["detail"] = "Interrupted"
                code = 130
        job.update(exit=code, end=time.time())
        save(target, job)
        return code


def replay(ref):
    """Replay a committed tree, with no project build artifacts copied into it."""
    commit = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options",
                                      ref + "^{commit}"], cwd=ROOT, text=True).strip()
    short = subprocess.check_output(["git", "rev-parse", "--short", commit],
                                    cwd=ROOT, text=True).strip()
    count = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", commit,
                                     "lean/QGCT/"], cwd=ROOT, text=True)
    n = sum(f.endswith(".lean") for f in count.splitlines())
    if not n:
        raise ValueError("Empty proof library")
    script = """
set -euo pipefail
check=.work/checkpoints/$1
mkdir -p "$check"
if [ -d "$check/lean" ]; then
  mv "$check/lean" "$check/lean-$(date -u +%s)-$$"
fi
git archive "$2" lean | tar -xf - -C "$check"
if [ -d lean/.lake/packages ]; then
  mkdir -p "$check/lean/.lake"
  if [ "$(uname -s)" = Darwin ]; then
    cp -cR lean/.lake/packages "$check/lean/.lake/" || cp -R lean/.lake/packages "$check/lean/.lake/"
  else
    cp -R --reflink=auto lean/.lake/packages "$check/lean/.lake/"
  fi
fi
cd "$check/lean"
export LEAN_NUM_THREADS=8
lake check --paranoid --json
# Reached only on success. A failed replay keeps its build for debugging.
rm -rf .lake
"""
    with replay_slot(commit):
        return run("replay-" + short, f"{n:,}-module sandboxed proof replay", "lean",
                   "Lake + 4 kernels", "", ["/bin/bash", "-c", script, "replay", short, commit],
                   worktree=WORK / "checkpoints" / short,
                   build_dir=WORK / "checkpoints" / short / "lean" / ".lake",
                   build_owner="replay", separate_stderr=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--replay", metavar="COMMIT")
    modes.add_argument("--build", metavar="MODULE")
    modes.add_argument("--seen", nargs="+", metavar="BRANCH",
                       help="record a roster confirmation for the named active native branches")
    parser.add_argument("--id", default="integration")
    parser.add_argument("--label", default="Unified proof library")
    args = parser.parse_args()
    if args.replay:
        return replay(args.replay)
    if args.seen:
        for name in args.seen:
            with exclusive("native-" + name) as path:
                job = json.loads(path.read_text())
                if job["provider"] != "native" or "exit" in job:
                    raise ValueError("No active native branch with that name")
                job["seen"] = time.time()
                save(path, job)
        return 0
    if not re.fullmatch(r"QGCT(?:\.\w+)*", args.build):
        parser.error("Expected QGCT module")
    lean = ROOT / "lean"
    version = (lean / "lean-toolchain").read_text().strip().split(":v")[-1]
    return run(args.id, args.label, "lean", "Lean " + version, "", ["lake", "build", args.build],
               cwd=lean, env={**os.environ, "LEAN_NUM_THREADS": "5"})


if __name__ == "__main__":
    sys.exit(main())
