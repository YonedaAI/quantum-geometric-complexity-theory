"""Read activity times, numeric retries and branch token counters for this session.

The UI is a local observer. It cannot reconnect or send a model request.
A missing, disabled, locked or incompatible event log is a normal condition.
"""
from datetime import datetime
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import sqlite3
import time

RETRY = "codex_core::responses_retry"
OUTPUT = "codex_core::stream_events_utils"
EVENTS = """
    SELECT ts, ts_nanos, id, target,
      CASE WHEN target=? THEN substr(feedback_log_body, -256) ELSE '' END
    FROM logs WHERE thread_id=? AND
     ((target=? AND feedback_log_body LIKE '%retrying response stream%')
       OR (target=? AND level='DEBUG' AND
           (feedback_log_body LIKE '%Output item item_type="message"%'
            OR feedback_log_body LIKE '%Output item item_type="function_call"%'
            OR feedback_log_body LIKE '%Output item item_type="custom_tool_call"%')))
    ORDER BY ts DESC, ts_nanos DESC, id DESC LIMIT 1000
"""


def stream_status(path=None, thread=None, now=None):
    """Report observed output after a retry. Silence by itself proves nothing."""
    home = Path(os.environ.get("CODEX_HOME") or Path.home() / ".codex")
    path = path or home / "logs_2.sqlite"
    thread = os.environ.get("CODEX_THREAD_ID") if thread is None else thread
    missing = dict(state="unavailable", detail="Chat telemetry unavailable")
    if not thread or not path.is_file():
        return missing
    now = time.time() if now is None else now
    try:
        db = sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True, timeout=0.15)
        try:
            rows = db.execute(EVENTS, (RETRY, thread, RETRY, OUTPUT)).fetchall()
        finally:
            db.close()
    except (OSError, sqlite3.Error):
        return missing
    if not rows:
        return missing
    event = next((r for r in rows if r[3] == OUTPUT), None)
    retry = next((r for r in rows if r[3] == RETRY), None)

    def clock(stamp):
        fmt = "%H:%M:%S" if 0 <= now - stamp < 86400 else "%Y-%m-%d %H:%M:%S"
        return datetime.fromtimestamp(stamp).strftime(fmt)

    result = dict(state="observed")
    if event:
        result["output_at"] = event[0]
        result["detail"] = "Chat output at " + clock(event[0])
    if retry:
        result["retry_at"] = retry[0]
        counts = re.search(r"\bretries=(\d{1,4})\s+max_retries=(\d{1,4})\b", retry[4])
        step = f" {counts[1]}/{counts[2]}" if counts else ""
        if event and event[:3] > retry[:3]:
            result.update(state="recovered", detail=result["detail"] +
                          " · resumed after retry" + step + " at " + clock(retry[0]))
        else:
            result.update(state="pending" if 0 <= now - retry[0] < 120 else "unconfirmed",
                          detail="Chat retry" + step + " at " + clock(retry[0]) +
                          " · no later output observed")
    return result


def branch_times(path=None, thread=None):
    """Look up only open child branches of this thread and their last update."""
    home = Path(os.environ.get("CODEX_HOME") or Path.home() / ".codex")
    path = path or home / "state_5.sqlite"
    thread = os.environ.get("CODEX_THREAD_ID") if thread is None else thread
    if not thread or not path.is_file():
        return {}
    try:
        db = sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True, timeout=0.15)
        try:
            return dict(db.execute("""
                SELECT substr(t.agent_path, 7), max(t.updated_at)
                FROM thread_spawn_edges AS e JOIN threads AS t ON e.child_thread_id=t.id
                WHERE e.parent_thread_id=? AND e.status='open' AND t.archived=0
                  AND t.agent_path LIKE '/root/%'
                GROUP BY t.agent_path
            """, (thread,)))
        finally:
            db.close()
    except (OSError, sqlite3.Error):
        return {}


WINDOW = 300
TAIL_BYTES = 4 * 1024 * 1024


@lru_cache(maxsize=12)
def _token_events(path, size, mtime_ns):
    """Cache only timestamps and cumulative counters. A long line can straddle the tail."""
    del mtime_ns  # A rewrite of the same size still invalidates the cache.
    with path.open("rb") as stream:
        stream.seek(max(0, size - TAIL_BYTES))
        chunk = stream.read(TAIL_BYTES)
    lines = chunk.split(b"\n")
    # Ignore a possibly split first record and any partial write at the end.
    events = []
    for line in lines[int(size > TAIL_BYTES):-1]:
        if b'"token_count"' not in line[:220] or b'"event_msg"' not in line[:140]:
            continue
        try:
            event = json.loads(line)
            if event["type"] != "event_msg" or event["payload"]["type"] != "token_count":
                continue
            counts = event["payload"]["info"]["total_token_usage"]
            values = tuple(counts[key] for key in ("input_tokens", "cached_input_tokens", "output_tokens"))
            if any(type(v) is not int or v < 0 for v in values) or values[1] > values[0]:
                continue
            dt = datetime.fromisoformat(event["timestamp"].replace("Z", "+00:00"))
            if dt.tzinfo is not None:
                events.append((dt.timestamp(), *values))
        except (KeyError, AttributeError, ValueError, TypeError, OverflowError, OSError):
            continue
    return tuple(events)


def recent_tokens(events, now):
    """Difference cumulative usage, counting cached input once and reasoning within output."""
    samples = [event for event in events if event[0] <= now]
    if not samples:
        return None
    start = now - WINDOW
    baseline = next((i for i in range(len(samples) - 1, -1, -1)
                     if samples[i][0] <= start), None)
    if baseline is None:
        return None  # No full window. Do not report a misleading zero.
    if samples[-1][0] <= start:
        return None  # A stale log cannot establish current usage.
    span = samples[baseline:]
    for a, b in zip(span, span[1:]):
        if any(y < x for x, y in zip(a, b)) or b[2] - a[2] > b[1] - a[1]:
            return None  # Counter reset or inconsistent snapshot.
    last = span[-1]
    uncached = (last[1] - span[0][1]) - (last[2] - span[0][2])
    return dict(seconds=WINDOW, sampled=last[0], output=last[3] - span[0][3],
                uncached=uncached, cached=last[2] - span[0][2])


def branch_tokens(names, home=None, thread=None, now=None):
    """Only open children of this session, selected by job name. Never return rollout contents."""
    home = home or Path(os.environ.get("CODEX_HOME") or Path.home() / ".codex")
    thread = os.environ.get("CODEX_THREAD_ID") if thread is None else thread
    path = home / "state_5.sqlite"
    if not thread or not names or not path.is_file():
        return {}
    now = time.time() if now is None else now
    try:
        db = sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True, timeout=0.15)
        try:
            rows = db.execute("""
                SELECT substr(t.agent_path, 7), t.rollout_path
                FROM thread_spawn_edges AS e JOIN threads AS t ON e.child_thread_id=t.id
                WHERE e.parent_thread_id=? AND e.status='open' AND t.archived=0
                  AND t.agent_path LIKE '/root/%'
                ORDER BY t.updated_at DESC
            """, (thread,)).fetchall()
        finally:
            db.close()
        base = (home / "sessions").resolve()
    except (OSError, sqlite3.Error, RuntimeError):
        return {}
    usage, visited = {}, set()
    for name, raw in rows:
        if name not in names or name in visited:
            continue
        visited.add(name)
        try:
            source = Path(raw).resolve(strict=True)
            if (base not in source.parents or source.suffix != ".jsonl"
                    or not source.is_file()):
                continue
            st = source.stat()
            sample = recent_tokens(_token_events(source, st.st_size, st.st_mtime_ns), now)
            if sample is not None:
                usage[name] = sample
        except (OSError, RuntimeError, ValueError, TypeError):
            continue
    return usage
