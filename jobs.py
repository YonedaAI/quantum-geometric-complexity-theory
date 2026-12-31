"""Show local research jobs, either in a terminal or on a loopback-only web page."""
import argparse
from functools import lru_cache
import math
import json
from collections import Counter
from datetime import datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

from verification import compare, replay, worker
from verification.session import branch_times, branch_tokens, stream_status

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".work"
ORDER = ["Running", "Retrying", "Blocked", "Failed", "Unknown", "Completed"]


def credit_sample():
    """Read only the selected Codex balance. Never forward identity or usage history."""
    try:
        result = subprocess.run(["codexbar", "usage", "--provider", "codex", "--json",
                                 "--log-level", "error"], stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL, check=True, timeout=8)
        record, = json.loads(result.stdout)
        credits = record["credits"]
        amount = credits["remaining"]
        stamp = datetime.fromisoformat(credits["updatedAt"].replace("Z", "+00:00"))
        if (record["provider"] != "codex" or credits.get("balanceReadSucceeded") is not True
                or type(amount) not in (int, float) or not math.isfinite(amount)
                or not stamp.tzinfo or not -60 <= time.time() - stamp.timestamp() <= 180):
            return None
        return {"remaining": math.floor(amount), "at": int(stamp.timestamp())}
    except (OSError, KeyError, AttributeError, ValueError, TypeError, OverflowError,
            subprocess.SubprocessError):
        return None


@lru_cache(maxsize=1)
def balance_for_minute(minute):
    return credit_sample()


def replay_report(log):
    """A successful exit alone cannot establish which kernels accepted a build."""
    try:
        data = replay.summary(json.loads(log.read_text()))
        return data if replay.accepted(data) else None
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        return None


def evidence(path, job):
    """Link only a final response, a selected source file, or a build summary."""
    note = WORK / "results" / (path.stem + ".json")
    meta = json.loads(note.read_text()) if note.exists() else {}
    links = {}
    provider = job["provider"]
    if provider == "codex":
        result = WORK / "codex" / (meta.get("output", job["name"]) + ".md")
        if result.exists() and result.stat().st_size:
            links["Research note"] = result.read_text().strip()
    if provider == "agy" and job.get("exit") == 0:
        log = WORK / job["log"]
        if log.is_file():
            # A CLI diagnostic by itself is not evidence of a completed review.
            lines = log.read_text().splitlines()
            # Keep diagnostic examples quoted in a review. Only trim the CLI preamble.
            body = []
            for line in lines:
                if line.startswith(("AGY_ERROR:", "[agy] print timeout")):
                    break
                if not body:
                    if line.startswith("error:"):
                        break
                    if not line.strip() or line.startswith(("warning:", "[agy] ")):
                        continue
                body.append(line)
            else:
                links["Research note"] = "\n".join(body).strip()
    if provider == "claude":
        if job.get("exit") == 0 and (WORK / job["log"]).exists():
            result = (WORK / job["log"]).read_text()
            if result.lstrip().startswith("{"):
                try:
                    record = json.loads(result)
                    if isinstance(record, dict) and record.get("type") == "result":
                        result = "" if record.get("is_error") else record.get("result", "")
                except ValueError:
                    pass
            if isinstance(result, str) and result.strip():
                links["Research note"] = "\n".join(line for line in result.splitlines()
                                                if not line.startswith("Warning: this sign-in"))
        elif "exit" not in job:
            result = WORK / "claude" / (job["name"] + ".json")
            if result.exists() and result.stat().st_size:
                try:
                    data = json.loads(result.read_text())
                    if not data.get("is_error") and data.get("result"):
                        links["Research note"] = data["result"]
                except ValueError:
                    pass
    if provider == "lean":
        log = WORK / job["log"]
        if path.stem.startswith("compare-"):
            if job.get("exit") == 0:
                try:
                    report = compare.history(path.stem.split("-")[1], json.loads(log.read_text()))
                    links["Comparator report"] = json.dumps(report, sort_keys=True, indent=2) + "\n"
                except (OSError, ValueError, KeyError, TypeError, AttributeError):
                    pass
        elif path.stem.startswith("replay-"):
            report = replay_report(log)
            if report:
                links["Replay report"] = json.dumps(report, sort_keys=True, indent=2) + "\n"
        elif log.exists():
            summary = [line for line in log.read_text(errors="replace").splitlines()
                       if line.startswith(("Build completed", "✔", "error: QGCT", "warning: QGCT"))]
            if summary:
                links["Build log"] = "\n".join(summary[-20:])
    for module in meta.get("modules", []):
        source = ROOT / "lean" / "QGCT" / (module + ".lean")
        if source.is_file():
            links[source.name] = source.read_text()
    links = {name: body for name, body in links.items() if body.strip()}
    return meta.get("summary", ""), links


def log_tail(log):
    with log.open("rb") as stream:
        stream.seek(max(0, log.stat().st_size - 4096))
        return stream.read().decode(errors="replace")


def stamp(when):
    dt = datetime.fromtimestamp(when)
    return dt.strftime("%H:%M:%S" if dt.date() == datetime.now().date() else "%b %d %H:%M")


def branch_edit(job):
    """Report the newest source or guide edit in assigned folders, never draft contents."""
    folders = [(WORK / job["name"], "*.md")]
    if not worker.KEY.fullmatch(job["name"]):
        return ""
    for name in job.get("sources", ()):
        if worker.KEY.fullmatch(name):
            folders.append((ROOT / "lean" / "QGCT" / name, "*.lean"))
    recent = None
    for folder, pattern in folders:
        if folder.is_symlink():
            continue
        for source in folder.glob(pattern):
            try:
                if source.is_symlink() or not source.is_file():
                    continue
                item = (source.stat().st_mtime, source.name)
            except OSError:
                continue
            if item[0] >= job["start"] and (not recent or item > recent):
                recent = item
    return f"Latest edit · {recent[1]} · {stamp(recent[0])}" if recent else ""


def read_job(path, processes, branches=None):
    job = json.loads(path.read_text())
    provider = job["provider"]
    name = job["name"]
    log = WORK / job["log"]
    pid = job.get("pid")
    executable = job.get("executable", "lake" if provider == "lean" else provider)
    running = pid is not None and processes.get(pid) == executable
    child = job.get("child")
    tool = "lake" if provider == "lean" else provider
    tool_pid = child if child and processes.get(child) == tool else None
    running = running or bool(tool_pid)
    status = "Running" if running else "Unknown"
    detail = ""
    branch = {}
    if provider == "native" and "exit" not in job:
        seen = (branches or {}).get(name)
        status = "Running" if seen and 0 <= time.time() - seen < 600 else "Unknown"
        detail = "Updated " + stamp(seen) if seen else "Thread update unavailable"
        branch = dict(seen=seen, edit=branch_edit(job))
    last = log.stat().st_mtime if log.exists() else job.get("seen", job["start"])
    if "exit" in job:
        status = "Completed" if job["exit"] == 0 else "Blocked"
        if job.get("fatal") or job["exit"] < 0:
            status = "Failed"
    elif not running and provider == "claude":
        output = WORK / "claude" / (name + ".json")
        if output.exists() and output.stat().st_size:
            try:
                result = json.loads(output.read_text())
                last = output.stat().st_mtime
                status = "Blocked" if result["is_error"] else "Completed"
                if status == "Blocked":
                    detail = "Provider declined" if result.get("stop_reason") == "refusal" else "CLI error"
            except (ValueError, KeyError):
                detail = "Incomplete response"
    elif not running and provider == "codex":
        output = WORK / "codex" / (name + ".md")
        if output.exists() and output.stat().st_size:
            last = output.stat().st_mtime
            status = "Completed"
    if status == "Running" and provider == "codex" and log.is_file():
        recent = log_tail(log).rstrip().splitlines()
        latest = recent[-1] if recent else ""
        if match := re.match(r"ERROR: Reconnecting\.\.\. (\d+/\d+)", latest):
            status, detail = "Retrying", f"Reconnecting {match[1]}"
        elif latest.startswith("warning: Falling back from WebSockets to HTTPS"):
            status, detail = "Retrying", "Switched to HTTPS"
    if status == "Running" and provider == "claude" and log.is_file():
        detail = "Awaiting final note"
        if "Warning: this sign-in can end" in log_tail(log):
            detail += " · sign-in may expire"
    if status == "Running" and provider == "agy":
        detail = "Awaiting review"
    diagnostics = WORK / job["stderr"] if "stderr" in job else log
    if not diagnostics.is_file():
        diagnostics = log
    if provider == "lean" and diagnostics.is_file():
        tail = log_tail(diagnostics)
        counts = re.findall(r"\[(\d+/\d+)\]", tail)
        total = re.search(r"Build completed successfully \((\d+) jobs\)", tail)
        if total:
            detail = total[1] + " tasks"
        elif counts:
            detail = counts[-1] + " tasks"
        if not running and "exit" not in job:
            if "Build completed successfully" in tail:
                status = "Completed"
            elif "error:" in tail:
                status = "Blocked"
    summary, links = evidence(path, job)
    if status == "Completed" and provider in ("codex", "claude", "agy") and not links.get("Research note"):
        status, detail = "Blocked", "Missing response"
    if status == "Blocked" and diagnostics.is_file():
        cause = worker.failure_reason(log_tail(diagnostics))
        if not detail or cause != "Needs attention":
            detail = cause
    if status == "Failed" and job.get("exit", 0) < 0:
        detail = "Process stopped by signal " + str(-job["exit"])
    if job.get("attempt", 1) > 1:
        if status == "Running":
            status = "Retrying"
        detail = " · ".join(filter(None, [f'Attempt {job["attempt"]}', detail]))
    active = status in ("Running", "Retrying")
    end = time.time() if active or branch else job.get("end", last)
    kind = "Other"
    if provider in ("codex", "claude", "agy"):
        kind = "Research note"
    elif provider == "lean" and path.stem.startswith("compare-"):
        kind = "Statement check"
        if status == "Completed":
            if "Comparator report" in links:
                report = json.loads(links["Comparator report"])
                prefix = "Earlier specification · " if report.get("previous_specification") else ""
                detail = prefix + str(len(report["theorems"])) + " matched · 4 checkers accepted"
            else:
                status, detail = "Blocked", "Missing or rejected statement check"
    elif provider == "lean" and path.stem.startswith("replay-"):
        kind = "Kernel replay"
        ref = path.stem[len("replay-"):]
        if re.fullmatch(r"[0-9a-f]{7,40}", ref):
            branch["revision"] = ref
        if status == "Completed":
            if "Replay report" in links:
                detail = "4 checkers accepted"
            else:
                status, detail = "Blocked", "Missing or rejected replay"
    elif provider == "lean":
        kind = "Lean build"
        if status == "Completed" and "Build completed successfully" not in links.get("Build log", ""):
            status, detail = "Blocked", "Missing build confirmation"
    elif provider == "native":
        kind = "Research branch"
    return dict(kind=kind, label=job["label"], model=job["model"], effort=job.get("effort", ""),
                state=status, detail=job.get("detail", detail), start=job["start"],
                elapsed=max(0, int(end - job["start"])), pid=pid if active else None,
                tool_pid=tool_pid if active else None,
                summary=summary, links=list(links), id=path.stem,
                previous=job.get("previous", ""), **branch)


def snapshot():
    processes = worker.processes()
    branches = branch_times()
    tokens = branch_tokens(branches)
    jobs = []
    for p in (WORK / "jobs").glob("*.json"):
        try:
            row = read_job(p, processes, branches)
            if row["kind"] == "Research branch" and row["id"].startswith("native-"):
                row["usage"] = tokens.get(row["id"][len("native-"):])
            jobs.append(row)
        except (OSError, UnicodeError, KeyError, TypeError, ValueError, AttributeError):
            jobs.append(dict(id=p.stem, kind="Other", label=p.stem, model="—", effort="",
                             state="Unknown", detail="Unreadable job record", start=p.stat().st_mtime
                             if p.is_file() else 0, elapsed=0, pid=None, links=[], summary="", previous=""))
    return sorted(jobs, key=lambda j: (ORDER.index(j["state"]), -j["start"], j["label"]))


def completed_outputs(jobs):
    return Counter(j["kind"] for j in jobs if j["state"] == "Completed")


def main_work():
    """Show the main session separately from the worker count and live states."""
    try:
        data = json.loads((WORK / "session-work.json").read_text())
        label = data["label"]
        if not isinstance(label, str) or not label.strip():
            return None
        return dict(label=label, edit=branch_edit(dict(name="main", start=0,
                                                       sources=data.get("sources", []))))
    except (OSError, UnicodeError, ValueError, KeyError, TypeError, AttributeError):
        return None


def active_counts(jobs):
    kinds = Counter(j["kind"] for j in jobs if j["state"] in ("Running", "Retrying"))
    return {"agents": kinds["Research note"] + kinds["Research branch"],
            "builds": kinds["Lean build"], "replays": kinds["Kernel replay"],
            "other": kinds["Other"], **({"comparisons": kinds["Statement check"]}
                                       if kinds["Statement check"] else {})}


def telemetry(job):
    if job.get("revision"):
        return "Commit " + job["revision"] + " · Local verification"
    if job["kind"] != "Research branch":
        return ""
    sample = job.get("usage")
    if sample is None:
        return "Recent usage unavailable"
    return (f'{sample["seconds"] // 60} min · {sample["output"]:,} output · '
            f'{sample["uncached"]:,} uncached input · {sample["cached"]:,} cached input tokens')


def checkpoint(jobs):
    accepted = [j for j in jobs if j["kind"] == "Kernel replay" and j["state"] == "Completed"]
    latest = max(accepted, key=lambda j: j["start"], default=None)
    tip = subprocess.run(["git", "rev-parse", "--short", "HEAD"], text=True,
                         capture_output=True, cwd=ROOT)
    dirty = subprocess.run(["git", "status", "--porcelain", "-uall", "--", "lean"],
                           capture_output=True, text=True, cwd=ROOT)
    print("Repository HEAD", tip.stdout.strip() if not tip.returncode else "unknown")
    print("Uncommitted Lean paths", len(dirty.stdout.splitlines()) if not dirty.returncode else "unknown")
    print("Latest accepted replay", latest["id"] if latest else "none recorded")
    print(stream_status()["detail"])
    print("Evidence", dict(completed_outputs(jobs)))
    for j in jobs:
        if j["state"] != "Completed":
            print(j["state"], j["id"], j["detail"], j["label"])
            if j.get("usage"):
                print("   ", telemetry(j))
    print("See research/RECOVERY.md for the handoff and verification commands.")


def terminal(watch):
    while True:
        jobs = snapshot()
        counts = Counter(j["state"] for j in jobs)
        if watch and sys.stdout.isatty():
            print("\033[2J\033[H", end="")
        print("YonedaAI   QGCT   ", datetime.now().strftime("%H:%M:%S"), "   ",
              "    ".join(f"{s} {counts[s]}" for s in ORDER if counts[s]))
        outputs = completed_outputs(jobs)
        print("Active    {agents} research agents · {builds} builds · {replays} replays".format(
              **active_counts(jobs)))
        print(stream_status()["detail"])
        if main := main_work():
            print("Main session", main["label"], main["edit"])
        print("   ".join(f"{kind} × {number}" for kind, number in sorted(outputs.items())))
        for j in jobs:
            if watch and j["state"] == "Completed":
                continue
            mins, secs = divmod(j["elapsed"], 60)
            hours, mins = divmod(mins, 60)
            timing = "thread age " if j["kind"] == "Research branch" else ""
            print(f'{j["state"]:<11} {j["label"]:<27} {j["model"]:<20} '
                  f'{timing}{hours:2}:{mins:02}:{secs:02}  {j["detail"]}')
            if telemetry(j):
                print(" " * 12 + telemetry(j))
            if j.get("edit"):
                print(" " * 12 + j["edit"])
        if not watch:
            break
        time.sleep(3)


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        port = str(self.server.server_port)
        if self.headers.get("Host") not in ("127.0.0.1:" + port, "localhost:" + port):
            return self.send_error(403)
        if self.path == "/":
            data = (ROOT / "jobs.html").read_bytes()
            mime = "text/html"
        elif self.path == "/api/credits" and getattr(self.server, "reserve", None) is not None:
            sample = balance_for_minute(int(time.monotonic() // 60))
            data = json.dumps({"balance": sample, "reserve": self.server.reserve}).encode()
            mime = "application/json"
        elif self.path == "/api/jobs":
            data = json.dumps(snapshot()).encode()
            mime = "application/json"
        elif self.path == "/api/status":
            jobs = snapshot()
            data = json.dumps(dict(jobs=jobs, active=active_counts(jobs),
                                   session=stream_status(), main=main_work())).encode()
            mime = "application/json"
        elif match := re.fullmatch(r"/results/([a-zA-Z0-9_-]+)/(\d{1,3})", self.path):
            path = WORK / "jobs" / (match[1] + ".json")
            if not path.is_file():
                return self.send_error(404)
            _, links = evidence(path, json.loads(path.read_text()))
            index = int(match[2])
            if index >= len(links):
                return self.send_error(404)
            data = list(links.values())[index].encode()
            mime = "text/plain"
        else:
            return self.send_error(404)
        self.send_response(200)
        self.send_header("Content-Type", mime + "; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *args):
        pass


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--watch", action="store_true", help="refresh running jobs every 3 seconds")
    modes.add_argument("--json", action="store_true", help="print one machine-readable snapshot")
    modes.add_argument("--checkpoint", action="store_true", help="show the current recovery handoff")
    modes.add_argument("--serve", action="store_true", help="serve the HTML dashboard")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--reserve", type=int, help="display CodexBar credits and reserve on the local dashboard")
    args = parser.parse_args()
    if args.reserve is not None and (args.reserve < 0 or not args.serve):
        parser.error("--reserve requires --serve and a nonnegative number")
    if not args.serve and hasattr(signal, "SIGPIPE"):
        signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    try:
        if args.serve:
            with ThreadingHTTPServer(("127.0.0.1", args.port), Handler) as server:
                server.reserve = args.reserve
                print(f"http://127.0.0.1:{server.server_port}/", flush=True)
                server.serve_forever()
        elif args.json:
            print(json.dumps(snapshot(), indent=2, ensure_ascii=False))
        elif args.checkpoint:
            checkpoint(snapshot())
        else:
            terminal(args.watch)
    except KeyboardInterrupt:
        pass
