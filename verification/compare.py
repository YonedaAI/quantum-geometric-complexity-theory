#!/usr/bin/env python3
"""Compare a solution against an independent statement in a fresh Lake project."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

if __package__:
    from . import replay, worker
else:
    import replay
    import worker


ROOT = Path(__file__).resolve().parents[1]
TRANSFER_V1 = ["YonedaAI.sat_transfer", "YonedaAI.finite_catalog", "YonedaAI.finite_rank"]
TRANSFER_V2 = TRANSFER_V1 + ["YonedaAI.witness_packing"]
TRANSFER_V3 = TRANSFER_V2 + ["YonedaAI.three_swaps", "YonedaAI.circuit_lower"]
TRANSFER_V4 = TRANSFER_V3 + ["YonedaAI.extended_catalog", "YonedaAI.fourth_rank",
                             "YonedaAI.circuit_ratio"]
TRANSFER_V5 = TRANSFER_V4 + ["YonedaAI.circuit_rate", "YonedaAI.walsh_minimum"]
TRANSFER_V6 = TRANSFER_V5 + ["YonedaAI.euclidean_compression", "YonedaAI.real_walsh_frontier",
                             "YonedaAI.complex_walsh_minimum", "YonedaAI.deletion_bursts"]
TRANSFER_V7 = TRANSFER_V6 + ["YonedaAI.walsh_penalty", "YonedaAI.support_count"]
TRANSFER_V8 = TRANSFER_V7 + ["YonedaAI.unit_support_density"]
TRANSFER_V9 = TRANSFER_V8 + ["YonedaAI.name_overhead", "YonedaAI.support_growth",
                             "YonedaAI.error_growth"]
HISTORICAL_TRANSFERS = (TRANSFER_V1, TRANSFER_V2, TRANSFER_V3, TRANSFER_V4, TRANSFER_V5,
                        TRANSFER_V6, TRANSFER_V7, TRANSFER_V8, TRANSFER_V9)
VOLUME = (["YonedaAI.superlinear_unit", "YonedaAI.superlinear_sat",
           "YonedaAI.superlinear_network", "YonedaAI.unit_error_antichain",
           "YonedaAI.unit_error_rate"], "SatVolume")
TARGETS = {
    "transfer": (TRANSFER_V9 + ["YonedaAI.error_profile", "YonedaAI.parity_price",
                                "YonedaAI.typical_boundary"],
                 "QGCT.Certified"),
    "extension": (["YonedaAI.first_columns", "YonedaAI.short_catalog", "YonedaAI.fifth_catalog",
                   "YonedaAI.exact_rank_through_five", "YonedaAI.fifth_rank",
                   "YonedaAI.restricted_error", "YonedaAI.strict_readout",
                   "YonedaAI.two_bit_optima"],
                  "QGCT.Supplement.Results"),
    "separation": (["YonedaAI.separation"], "QGCT"),
}


def validate(target, config):
    _validate_config(target, config, TARGETS[target])


def _validate_config(target, config, expected):
    name, module = expected
    if (config["challenge_module"] != "Challenge" or config["solution_module"] != module
            or config["theorem_names"] != name or config.get("definition_names")
            or set(config["permitted_axioms"]) != replay.STANDARD
            or config.get("external_kernels")):
        raise ValueError("Unexpected comparator configuration for " + target)


def summarize(target, result):
    return _checked_result(target, result, TARGETS[target])


def history(target, result):
    """Render old dashboard reports against their original statement set only."""
    if target == "volume":
        return _checked_result(target, result, VOLUME)
    if target == "transfer":
        for previous in HISTORICAL_TRANSFERS:
            if result["report"]["config"]["theorem_names"] == previous:
                return dict(_checked_result(target, result, (previous, "QGCT.Certified")),
                            previous_specification=True)
    return summarize(target, result)


def _checked_result(target, result, expected):
    report = result["report"]
    _validate_config(target, report["config"], expected)
    stages = {k: report[k]["judgement"] for k in (
        "resolve_dependencies", "build_challenge", "export_challenge",
        "build_solution", "export_solution", "check_axioms")}
    comparisons = {k: v["judgement"] for k, v in report["compare_statements"].items()}
    kernels = {k: v["judgement"] for k, v in report["kernel_reports"].items()}
    checked = dict(theorems=expected[0], judgement=result["judgement"], sandboxed=result["sandboxed"],
                   stages=stages, comparisons=comparisons, kernels=kernels,
                   permitted_axioms=sorted(replay.STANDARD))
    if not accepted(checked, expected):
        raise ValueError("Incomplete or unsuccessful statement check")
    return checked


def accepted(receipt, expected):
    """Use the same criteria for a fresh result and its release record."""
    required = {"resolve_dependencies", "build_challenge", "export_challenge",
                "build_solution", "export_solution", "check_axioms"}
    return (receipt["sandboxed"] is True and receipt["judgement"] == "accepted"
            and receipt["theorems"] == expected[0]
            and receipt["permitted_axioms"] == sorted(replay.STANDARD)
            and set(receipt["stages"]) == required
            and set(receipt["stages"].values()) == {"success"}
            and set(receipt["kernels"]) == replay.KERNELS
            and set(receipt["kernels"].values()) == {"success"}
            and {"comparator", "con-leche"} <= set(receipt["comparisons"])
            and set(receipt["comparisons"].values()) == {"success"})


def check_challenge(path):
    """Keep the trusted statement files independent of every local solution."""
    names = list(replay.imports(path))
    if not names or any(name.split(".")[0] not in {"Mathlib", "Cslib", "CslibFrontier"}
                        for name in names):
        raise ValueError("Challenge imports must use upstream libraries only: " + str(path))


def prepare(root, dest, target):
    """Copy source files only. The trusted challenge is a separate library."""
    workspace = root / "lean"
    trusted = root / "verification" / "challenges"
    challenge = trusted / (target.capitalize() + ".lean")
    config = trusted / (target + ".json")
    check_challenge(challenge)
    validate(target, json.loads(config.read_text()))
    if target == "extension":
        if __package__:
            from . import supplement
        else:
            import supplement
        metadata = supplement.stage(root, dest, TARGETS[target][1])
    else:
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "QGCT.lean"):
            shutil.copyfile(workspace / name, dest / name)
        for item in (workspace / "QGCT").rglob("*.lean"):
            out = dest / item.relative_to(workspace)
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(item, out)
        metadata = replay.source(dest)
    shutil.copyfile(challenge, dest / "Challenge.lean")
    check_challenge(dest / "Challenge.lean")
    shutil.copyfile(config, dest / "comparator.json")
    with (dest / "lakefile.toml").open("a") as f:
        f.write('\n[[lean_lib]]\nname = "Challenge"\n')
    for name, path in (("challenge", dest / "Challenge.lean"), ("config", dest / "comparator.json"),
                       ("comparator_lakefile", dest / "lakefile.toml")):
        metadata[name + "_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    validate(target, json.loads((dest / "comparator.json").read_text()))
    if (dest / ".lake").exists():
        raise ValueError("Expected an empty build directory")
    return metadata


def compare(args):
    root = args.source.resolve()
    worker.WORK.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="compare-", dir=worker.WORK) as tmp:
        dest = Path(tmp)
        metadata = prepare(root, dest, args.target)
        with worker.replay_slot(comparison_key(args.target, metadata)):
            return run_prepared(args, root, dest, metadata)


def comparison_key(target, metadata):
    """Deduplicate a specific source and challenge, allowing other snapshots to queue."""
    digest = hashlib.sha256(json.dumps(metadata, sort_keys=True).encode()).hexdigest()
    return f"comparator-{target}-{digest}"


def invoke(args, dest, metadata):
    claims = VOLUME if args.target == "volume" else TARGETS[args.target]
    print("Checking", claims[0], "on", metadata["source_sha256"],
          file=sys.stderr, flush=True)
    cmd = ["lake", "comparator", "--paranoid", "--json"]
    env = {**os.environ, "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "8")}
    if args.track:
        key = f"compare-{args.target}-{metadata['source_sha256'][:10]}"
        label = {"transfer": "SAT transfer, swaps, packing and gate bounds",
                 "volume": "Superlinear SAT circuit and network bounds",
                 "extension": "Five thresholds and sharp parity readout",
                 "separation": "P versus NP"}[args.target]
        code = worker.run(key, label + " · statement comparison", "lean", "Lake + 4 kernels",
                          "", cmd, cwd=dest, env=env, build_owner="temporary", separate_stderr=True)
        log = worker.WORK / "logs" / (key + ".log")
        raw = log.read_text()
        if code:
            sys.stderr.write(log.with_suffix(".err").read_text(errors="replace")[-4000:])
    else:
        with worker.build_slot(dest):
            proc = subprocess.run(cmd, cwd=dest, env=env, stdout=subprocess.PIPE, text=True)
        code, raw = proc.returncode, proc.stdout
    if args.report:
        args.report.write_text(raw)
    if code:
        sys.stderr.write(raw[-4000:])
        raise SystemExit(code)
    return json.loads(raw)


def run_prepared(args, root, dest, metadata):
    result = invoke(args, dest, metadata)
    receipt = {**metadata, **summarize(args.target, result)}
    if args.target == "extension":
        with tempfile.TemporaryDirectory(dir=worker.WORK) as tmp:
            if prepare(root, Path(tmp), args.target) != metadata:
                raise ValueError("Revised sources changed during comparison")
    elif replay.source(root / "lean") != {k: receipt[k] for k in
            ("source_sha256", "toolchain", "modules_excluding_root")}:
        raise ValueError("Solution sources changed during comparison")
    trusted = root / "verification" / "challenges"
    for key, name in (("challenge", args.target.capitalize() + ".lean"),
                      ("config", args.target + ".json")):
        if hashlib.sha256((trusted / name).read_bytes()).hexdigest() != receipt[key + "_sha256"]:
            raise ValueError("Challenge changed during comparison")
    if args.expect and json.loads(args.expect.read_text()) != receipt:
        raise ValueError("This receipt records a different source tree or judgement")
    text = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if args.save:
        args.save.write_text(text)
    print(text, end="")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--source", type=Path, default=ROOT, help="checkout or archive root")
    parser.add_argument("--report", type=Path, help="write Lake's detailed JSON output locally")
    parser.add_argument("--track", action="store_true", help="show on the local job dashboard")
    parser.add_argument("--save", type=Path, help="write a receipt only after acceptance")
    parser.add_argument("--expect", type=Path, help="require a matching comparison receipt")
    args = parser.parse_args()
    return compare(args)


if __name__ == "__main__":
    sys.exit(main())
