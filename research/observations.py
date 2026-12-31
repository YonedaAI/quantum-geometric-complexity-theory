#!/usr/bin/env python3
"""Audit *supplied* binary-language observations with the Deletion equations.

This proposes certificates. Lean checks each proposed cut and all labels
from scratch. No answers are filled in, including on truncated inputs.
"""
import argparse
import json
import sys
from pathlib import Path


def unique_pairs(items):
    result = {}
    for key, value in items:
        if key in result:
            raise ValueError(f"duplicate word {key!r}")
        result[key] = value
    return result


def read_table(text):
    answers = json.loads(text, object_pairs_hook=unique_pairs)
    if not isinstance(answers, dict) or not answers:
        raise ValueError("expected a nonempty object mapping bit strings to 0 or 1")
    for word, value in answers.items():
        if set(word) - set("01"):
            raise ValueError(f"nonbinary word {word!r}")
        if type(value) is not int or value not in (0, 1):
            raise ValueError(f"expected 0 or 1 for {word!r}")
    return answers


def frames(word):
    """Half-open spans of tagged fields, with CSLib's incomplete-final-tag rule."""
    i = 0
    while i < len(word):
        start = i
        while i + 1 < len(word) and word[i] == "1":
            i += 2
        payload = word[start+1:i:2]
        i = min(i + 1, len(word))
        yield start, i, payload


def literal(payload):
    # Decoder.pair takes a framed little-endian natural and a raw Boolean.
    _, end, bits = next(frames(payload), (0, 0, ""))
    return int(bits[::-1] or "0", 2), payload[end:end+1] == "1"


def equations(word):
    """Reject empty clauses first, then propose cuts or check units."""
    forks, units = [], {}
    consistent = True
    for start, _, clause in frames(word):
        spans = list(frames(clause))
        if len(spans) > 1:
            # Outer payload bit k occupies positions start+2k and start+2k+1.
            forks.append(tuple(word[:start+2*i] + word[start+2*j:]
                               for i, j, _ in spans[:2]))
        elif not spans:
            return [], 0
        else:
            v, sign = literal(spans[0][2])
            if units.setdefault(v, sign) != sign:
                consistent = False
    return forks, None if forks else int(consistent)


def audit(answers):
    """Choose covered supports first, preserving all observed local failures."""
    supported, failures, pending = {}, [], []
    for x in sorted(answers, key=lambda s: (len(s), s)):
        forks, unit = equations(x)
        if unit is not None:
            if unit != answers[x]:
                failures.append((x, x, x))
            else:
                supported[x] = (x, x, x)
            continue
        bad = False
        pair = None
        for y, z in forks:
            if y not in answers or z not in answers:
                continue
            if answers[x] != (answers[y] | answers[z]):
                failures.append((x, y, z))
                bad = True
                break
            if pair is None and y in supported and z in supported:
                pair = (x, y, z)
        if not bad:
            if pair is None:
                pending.append(x)
            else:
                supported[x] = pair
    return list(supported.values()), failures, pending


def lean_word(word):
    return "[" + ", ".join("true" if b == "1" else "false" for b in word) + "]"


def proposed_proof(answers, supported, failures):
    """Send explicit observations as data only. Lean evaluates the checker."""
    def bit(w):
        return "true" if answers[w] else "false"

    def entry(w):
        return f"({lean_word(w)}, {bit(w)})"

    lines = ["import QGCT.Deletion.Records", "open QGCT.Deletion",
             "namespace Observations", ""]
    if supported:
        rows = ",\n  ".join("(" + ", ".join(map(entry, row)) + ")" for row in supported)
        lines += ["def checked : List Row := [", "  " + rows + "]", "",
                  "theorem supported_correct {e : Entry} (h : e ∈ checked.map Prod.fst) :",
                  "    Accurate e := accepts_correct (R := checked) (by decide +kernel) h",
                  "#print axioms supported_correct", ""]
    if failures:
        # The first violation minimizes parent length among those observed here.
        x, y, z = failures[0]
        args = " ".join(map(lean_word, (x, y, z))) + " " + " ".join(map(bit, (x, y, z)))
        lines += [f"theorem mismatch : alarm {args} = true := by decide +kernel",
                  "theorem cannot_all_be_right (F : Set Word)"]
        for name, word in zip("xyz", (x, y, z)):
            lines.append(f"    (h{name} : {lean_word(word)} ∈ F ↔ {bit(word)} = true)")
        lines += ["    : " + " ∨ ".join(f"¬ Right F {lean_word(w)}" for w in (x, y, z)) + " :=",
                  "  refutes_alarm mismatch hx hy hz", "#print axioms cannot_all_be_right", ""]
    return "\n".join(lines + ["end Observations", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("observations", help="JSON path or - for stdin")
    parser.add_argument("--lean", type=Path, help="write a new file for lake env lean")
    args = parser.parse_args()
    try:
        raw = (sys.stdin.read() if args.observations == "-" else
               Path(args.observations).read_text(encoding="utf-8"))
        answers = read_table(raw)
        supported, failures, pending = audit(answers)
        if args.lean:
            with args.lean.open("x", encoding="utf-8") as f:
                f.write(proposed_proof(answers, supported, failures))
    except (ValueError, OSError) as err:
        parser.error(str(err))
    print(json.dumps({
        "screen": "contradiction" if failures else "incomplete" if pending else "covered",
        "observations": len(answers),
        "supported": len(supported),
        "contradictions": len(failures),
        "first_conflict": ([[w, answers[w]] for w in failures[0]] if failures else None),
        "pending": len(pending),
        "first_pending": pending[0] if pending else None,
        "kernel_checked": False,
    }, indent=2))


if __name__ == "__main__":
    main()
