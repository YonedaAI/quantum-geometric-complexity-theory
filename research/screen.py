#!/usr/bin/env python3
"""Small exact counterexamples for proposed steps in the comparison-table argument.

Every run enumerates the indicated finite domains from scratch. No search here
decides SAT or establishes an asymptotic claim. A surviving conjecture still
needs a proof. Edit the two rule lists to try another universally quantified
claim about these objects. A refutation prints its full finite input.
"""
import argparse
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json


def rank(rows):
    """Gaussian elimination over the rationals with integer row operations."""
    a = [list(row) for row in rows]
    k = 0
    for col in range(len(a[0])):
        pivot = next((j for j in range(k, len(a)) if a[j][col]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        for i in range(k + 1, len(a)):
            m = a[i][col]
            if m:
                a[i] = [a[k][col]*x - m*y for x, y in zip(a[i], a[k])]
        k += 1
        if k == len(a):
            break
    return k


def threshold_case(budget, thresholds):
    """Use budget + 1 for every column beyond the budget."""
    values = sorted(set(thresholds))
    rows = list(range(budget + 1))
    visible = len(values) - int(values[-1] > budget)
    binary = [[int(t <= i) for t in thresholds] for i in rows]
    signed = [[2*b - 1 for b in row] for row in binary]
    levels = [sum(t <= i for t in values) for i in rows]
    row_index = [(a - 1) % len(values) for a in levels]
    polarity = [1 if a else -1 for a in levels]
    column_index = [values.index(t) for t in thresholds]
    lifted = [[p * (1 if b <= a else -1) for b in column_index]
              for p, a in zip(polarity, row_index)]
    return dict(budget=budget, thresholds=thresholds, visible=visible,
                clipped_count=len(values), binary_rank=rank(binary), signed_rank=rank(signed),
                row_index=row_index, polarity=polarity, column_index=column_index,
                reconstructs=(lifted == signed))


def thresholds(bound):
    # One representative per nondecreasing clipped threshold vector. This
    # covers all repetitions, empty visible sets and truncations at the top.
    for c in range(bound):
        for length in range(1, bound + 1):
            for v in combinations_with_replacement(range(1, c+2), length):
                yield threshold_case(c, v)


def measure_case(weights):
    """Nonnegative integers represent a joint law up to a common factor."""
    rows = [sum(w) for w in weights]
    cols = [sum(v) for v in zip(*weights)]
    total = sum(rows)
    if not total:
        raise ValueError("A law must have positive mass")
    d = rank(weights)
    envelope = [max(Fraction(row[j], p) for row, p in zip(weights, rows) if p)
                for j in range(len(cols))]
    excess = max(total*w - d*p*q for row, p in zip(weights, rows)
                 for w, q in zip(row, cols))
    return dict(weights=weights, total=total, rank=d,
                row_sums=rows, column_sums=cols, envelope=envelope,
                sum_maxima=sum(envelope), marginal_excess=excess)


def measures(side, cap):
    for n in range(1, side+1):
        for flat in product(range(cap+1), repeat=n*n):
            if not any(flat):
                continue
            yield measure_case([flat[i:i+n] for i in range(0, n*n, n)])


# The two deliberately overstrong guesses serve as negative controls.
TABLE_RULES = {
    "visible count predicts signed rank": lambda x: x["signed_rank"] == max(1, x["visible"]),
    "visible count predicts binary rank": lambda x: x["binary_rank"] == x["visible"],
    "clipped count predicts signed rank": lambda x: x["signed_rank"] == x["clipped_count"],
    "signed pullback recovers all entries": lambda x: x["reconstructs"],
    "both index maps are onto": lambda x: (
        set(x["column_index"]) == set(x["row_index"]) == set(range(x["clipped_count"]))),
}
LAW_RULES = {
    "rank times product of marginals dominates every cell": lambda x: x["marginal_excess"] <= 0,
    "sum of conditional column maxima is at most rank": lambda x: x["sum_maxima"] <= x["rank"],
}


def screen(cases, rules):
    """Keep the first counterexample in enumeration order, plus full counts."""
    result = {key: dict(tested=0, violations=0, first=None) for key in rules}
    for case in cases:
        for key, rule in rules.items():
            outcome = rule(case)
            if not isinstance(outcome, bool):
                raise TypeError("Rule did not return a boolean: " + key)
            item = result[key]
            item["tested"] += 1
            if not outcome:
                item["violations"] += 1
                if item["first"] is None:
                    item["first"] = case
    if any(not r["tested"] for r in result.values()):
        raise ValueError("Empty test domain")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=6, help="maximum table side")
    parser.add_argument("--law-side", type=int, default=3, help="maximum side of an integer law")
    parser.add_argument("--cap", type=int, default=2, help="largest integer cell weight")
    args = parser.parse_args()
    if min(args.size, args.law_side, args.cap) < 1:
        parser.error("Each bound must be positive.")
    results = dict(bounds=vars(args), arithmetic="integer and rational",
                   evidence="finite enumeration only",
                   tables=screen(thresholds(args.size), TABLE_RULES),
                   measures=screen(measures(args.law_side, args.cap), LAW_RULES))
    print(json.dumps(results, indent=2, default=str))


if __name__ == "__main__":
    main()
