"""Run one new text-only research note. No loop or background scheduler."""
import argparse
import json
import re
import sys

from verification import worker

PREFIX = ("Work on the mathematical question below with no tools or file changes. "
          "State assumptions exactly. Distinguish proved results, obstacles and conjectures. "
          "Return a concise standalone note.\n\n")
SHORT = ("Answer one tractable subclaim in at most 500 words. "
         "Give a proof or identify the precise obstruction. Do not use tools, "
         "try multiple approaches or draft a full paper.\n\n")


def command(provider, model, effort, prompt, output):
    if provider == "claude":
        return ["claude", "-p", "--model", model, "--effort", effort,
                "--permission-mode", "plan", "--tools", "", "--no-session-persistence",
                "--disable-slash-commands", "--strict-mcp-config", "--output-format", "text", prompt]
    return ["codex", "exec", "--strict-config", "--model", model, "--effort", effort,
            "--sandbox", "read-only", "--no-read-memories", "--ephemeral",
            "--output-last-message", str(output), prompt]


def codex_retry(log, topic, output):
    """Only an explicit recovery of a read-only job with a known transport failure."""
    if output.exists() and output.stat().st_size:
        return False
    result = log.read_text(errors="replace")
    if worker.failure_reason(result) != worker.DECODE_REASON:
        return False
    header, marker, tail = result.partition("\nuser\n" + PREFIX + topic.rstrip() + "\n\n")
    if not marker or "sandbox: read-only" not in header.splitlines():
        return False
    errors = [line for line in tail.splitlines() if line.lower().startswith("error:")]
    return (tail.rstrip().endswith(worker.DECODE_FAILURE)
            and errors and errors[-1] == worker.DECODE_FAILURE
            and all(e == worker.DECODE_FAILURE or re.fullmatch(r"ERROR: Reconnecting\.\.\. \d+/\d+", e)
                    for e in errors))


def run(name, label, topic, provider, model, effort, *, recover=False):
    if not topic.strip() or not worker.KEY.fullmatch(name) or provider not in ("codex", "claude"):
        raise ValueError("Invalid note request")
    output = worker.WORK / "codex" / (name + ".md")
    output.parent.mkdir(parents=True, exist_ok=True)
    log = worker.WORK / "logs" / (name + ".log")
    record = worker.WORK / "jobs" / (name + ".json")
    if recover:
        old = json.loads(record.read_text())
        if ((old["provider"], old["model"], old["label"]) !=
                (provider, model, label) or old.get("attempt", 1) != 1 or old.get("exit") != 1):
            raise ValueError("Expected one unsuccessful first attempt on this label and model")
        if provider == "codex":
            if not codex_retry(log, topic, output):
                raise ValueError("No eligible Codex network recovery")
            return worker.run(name, label, provider, model, "high",
                              command(provider, model, "high", SHORT + topic, output),
                              previous=worker.DECODE_REASON + ". One shorter read-only recovery.",
                              recovery_of=old)
        code = 1
    else:
        if record.exists():
            raise ValueError("Already recorded. Use a new key for a new topic.")
        code = worker.run(name, label, provider, model, effort,
                          command(provider, model, effort, PREFIX + topic, output))
    if provider != "claude" or code != 1:
        return code
    # A client limit on a read-only text job permits one shorter answer.
    # Transport errors, provider blocks and refusals never take this path.
    result = log.read_text(errors="replace")
    reason = worker.failure_reason(result)
    lines = [line for line in result.splitlines()
             if line.strip() and not line.startswith("Warning: this sign-in")]
    if (len(lines) != 1 or not worker.output_limit(lines[0]) or
            not reason.startswith("Output limit reached")):
        if recover:
            raise ValueError("No eligible output limit error")
        return code
    return worker.run(name, label, provider, model, "high",
                      command(provider, model, "high", SHORT + topic, output),
                      previous=reason + ". Retried once with a shorter brief.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("id")
    parser.add_argument("label")
    parser.add_argument("--provider", choices=["codex", "claude"], required=True)
    parser.add_argument("--model", required=True)
    parser.add_argument("--effort", required=True)
    parser.add_argument("--recover", action="store_true",
                        help="retry one eligible Claude output limit or Codex response decoding error")
    args = parser.parse_args()
    return run(args.id, args.label, sys.stdin.read(), args.provider, args.model, args.effort,
               recover=args.recover)


if __name__ == "__main__":
    sys.exit(main())
