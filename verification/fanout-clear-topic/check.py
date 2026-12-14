#!/usr/bin/env python3
"""Check the fanout membership clearing Equal theorems against an independently pinned closure."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import stat
import subprocess
import tempfile

HERE = Path("verification/fanout-clear-topic")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "99440cf01cbf01faef687b55b775ffbf4efdfe8d"
PRIOR_CANDIDATE = "539bd6c9d142c734a08b7b1bbbb5e65e181a4b2d"
# Load the pinned peer-topic lookup proofs only after the independent import audit and byte export.
SUPPORT = (
    ("DecayRISCV64Expansion", "PeerOtherX86_64Steps", "QCloseX86_64Steps", "QEventRISCV64Decode",
     "QEventRISCV64Interleavings", "SeenDeliveredARM64Steps", "SeenDeliveredX86_64Steps",
     "SendsPartialInput",),
    ("DecayRISCV64Retire", "McSentX86_64Steps", "PartialFlagsARM64Steps", "PartialFlagsX86_64Steps",
     "QEventRISCV64Fetch",),
    ("PartialFlagsARM64Path", "PartialFlagsARM64Schedule", "PartialFlagsX86_64Locality",
     "PartialFlagsX86_64Slice", "QEventRISCV64Boundary", "QEventRISCV64Steps",),
    ("PartialFlagsARM64Equal", "PartialFlagsX86_64Path", "PartialFlagsX86_64Schedule",
     "QEventRISCV64Support",),
    ("PartialFlagsX86_64Call", "WantsPartialARM64Calls",),
    ("PartialFlagsX86_64Equal", "WantsPartialARM64Prefix",),
    ("WantsPartialX86_64Calls",),
    ("WantsPartialX86_64Prefix",),
    ("WantsPartialX86_64Flags",),
    ("WantsPartialX86_64SuffixSteps",),
    ("WantsPartialX86_64Locality",),
)
EXPECTED = (
    ("Reference/Decay", "Reference/FanoutClearTopic",),
    ("Models/DecayRISCV64Scalar", "Models/FanoutClearTopicARM64", "Models/FanoutClearTopicRISCV64",
     "Models/FanoutClearTopicX86_64",),
    ("Requirements/FanoutClearTopicARM64", "Requirements/FanoutClearTopicRISCV64",
     "Requirements/FanoutClearTopicX86_64",),
    ("Requirements/FanoutClearTopicARM64Equal", "Requirements/FanoutClearTopicRISCV64Equal",
     "Requirements/FanoutClearTopicX86_64Equal",),
)
SUBMISSION = (
    ("FanoutClearTopicARM64Calls", "FanoutClearTopicRISCV64Decode", "FanoutClearTopicX86_64Calls",),
    ("FanoutClearTopicARM64Memory", "FanoutClearTopicRISCV64Fetch", "FanoutClearTopicX86_64Memory",),
    ("FanoutClearTopicARM64Prefix", "FanoutClearTopicRISCV64Calls", "FanoutClearTopicX86_64Stack",),
    ("FanoutClearTopicARM64Loop", "FanoutClearTopicRISCV64Boundary", "FanoutClearTopicRISCV64Commute",
     "FanoutClearTopicX86_64Prefix",),
    ("FanoutClearTopicARM64Bridge", "FanoutClearTopicARM64Return", "FanoutClearTopicRISCV64Locality",
     "FanoutClearTopicX86_64Loop",),
    ("FanoutClearTopicARM64EnterLeaf", "FanoutClearTopicRISCV64Prefix", "FanoutClearTopicX86_64Invoke",),
    ("FanoutClearTopicARM64Apply", "FanoutClearTopicARM64Scratch", "FanoutClearTopicRISCV64Spill",
     "FanoutClearTopicX86_64Leaf",),
    ("FanoutClearTopicARM64Schedule", "FanoutClearTopicARM64Write", "FanoutClearTopicRISCV64Setup",
     "FanoutClearTopicX86_64Row", "FanoutClearTopicX86_64Scratch",),
    ("FanoutClearTopicARM64Iterate", "FanoutClearTopicRISCV64Control", "FanoutClearTopicX86_64Decision",),
    ("FanoutClearTopicARM64Finish", "FanoutClearTopicRISCV64Loop", "FanoutClearTopicX86_64Write",),
    ("FanoutClearTopicARM64Outcome", "FanoutClearTopicRISCV64Invoke", "FanoutClearTopicX86_64Iterate",),
    ("FanoutClearTopicARM64Footprint", "FanoutClearTopicARM64Frame", "FanoutClearTopicRISCV64Leaf",
     "FanoutClearTopicX86_64Return",),
    ("FanoutClearTopicARM64", "FanoutClearTopicRISCV64Row", "FanoutClearTopicX86_64Outcome",),
    ("FanoutClearTopicRISCV64Write", "FanoutClearTopicX86_64Footprint",),
    ("FanoutClearTopicRISCV64Advance", "FanoutClearTopicX86_64Locality",),
    ("FanoutClearTopicRISCV64Memory", "FanoutClearTopicRISCV64Restore", "FanoutClearTopicX86_64Schedule",),
    ("FanoutClearTopicRISCV64Return", "FanoutClearTopicX86_64Unique",),
    ("FanoutClearTopicRISCV64Snapshot", "FanoutClearTopicX86_64Frame",),
    ("FanoutClearTopicRISCV64Cursor", "FanoutClearTopicX86_64Trace",),
    ("FanoutClearTopicRISCV64Finish", "FanoutClearTopicX86_64",),
    ("FanoutClearTopicRISCV64Access", "FanoutClearTopicRISCV64Schedule", "FanoutClearTopicRISCV64Trace",
     "FanoutClearTopicRISCV64Unique",),
    ("FanoutClearTopicRISCV64",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+X86.Effects", "+X86.Theorems",
    "Models.DecayRISCV64",
    "Models.McSentX86_64",
    "Models.PartialFlagsARM64",
    "Models.PartialFlagsARM64Contract",
    "Models.PartialFlagsX86_64",
    "Models.PartialFlagsX86_64Contract",
    "Models.PeerOtherX86_64",
    "Models.PeerTopicAtRISCV64",
    "Models.PeerTopicAtX86_64",
    "Models.QEventRISCV64",
    "Models.QEventRISCV64Schedule",
    "Models.QResetRISCV64",
    "Models.SeenDeliveredARM64Contract",
    "Models.SeenDeliveredX86_64",
    "Models.VarintLengthX86_64Trace",
    "Proofs.ConnHandleRISCV64Registers",
    "Proofs.HandleARM64Steps",
    "Proofs.MplexHeader",
    "Proofs.MplexHeaderARM64",
    "Proofs.MplexHeaderRISCV64Boundary",
    "Proofs.MplexHeaderRISCV64Frame",
    "Proofs.MplexHeaderX86_64",
    "Proofs.MplexHeaderX86_64Concurrency",
    "Proofs.ParamsX86_64Steps",
    "Proofs.PeerTopicAtARM64Concurrency",
    "Proofs.PeerTopicAtARM64Equal",
    "Proofs.PeerTopicAtRISCV64Equal",
    "Proofs.PeerTopicAtX86_64Concurrency",
    "Proofs.PeerTopicAtX86_64Equal",
    "Proofs.RISCV64LinuxRAM",
    "Proofs.ShellAddressRISCV64Operands",
    "Proofs.ShellAddressX86_64Steps",
    "Proofs.ShellEntryX86_64",
    "Proofs.ShellPollSetRISCV64Boundary",
    "Proofs.ShellPollSetRISCV64RAM",
    "Proofs.ShellRoomRISCV64Steps",
    "Proofs.ShellSizeARM64Steps",
    "Proofs.ShellSizeRISCV64Steps",
    "Proofs.ShellSizeX86_64Steps",
    "Proofs.TopicAtARM64Equal",
    "Proofs.TopicAtX86_64Concurrency",
    "Proofs.TopicAtX86_64Equal",
    "Proofs.VarintGetRISCV64Steps",
    "Proofs.VarintLengthARM64Concurrency",
    "Proofs.VarintLengthRISCV64Fetch",
    "Proofs.VarintLengthRISCV64Output",
    "Proofs.VarintLengthX86_64Concurrency",
    "Proofs.VarintPutX86_64",
    "Proofs.VarintPutX86_64Concurrency",
    "Proofs.WakeAtRISCV64RAM",
    "Reference.PeerTopicAt",
    "Reference.QEvent",
    "Reference.SendsPartial",
    "Reference.TopicAt",
    "Requirements.PartialFlagsARM64Equal",
    "Requirements.PartialFlagsX86_64Equal",
    "Requirements.PeerTopicAtARM64Equal",
    "Requirements.PeerTopicAtRISCV64Equal",
    "Requirements.PeerTopicAtX86_64Equal",
    "Requirements.QCloseX86_64",
    "Requirements.QEventRISCV64",
    "Requirements.WantsPartialARM64",
    "Requirements.WantsPartialARM64Equal",
    "Requirements.WantsPartialX86_64Equal",
)
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := (args.takeWhile (· != "--forbidden")).toArray.map fun module => { module := module.toName }
  let additional := (args.dropWhile (· != "--forbidden")).drop 1
  let env ← importModules roots {} (loadExts := false)
  for module in env.header.moduleNames do
    if additional.contains module.toString || module.toString.startsWith "Proofs.FanoutClearTopic" then
      throw (IO.userError s!"unexpected candidate provider in reviewed closure: {module}")
  IO.println s!"EXPECTED IMPORTS PASS {env.header.moduleNames.size} reviewed modules"
"""

def output(command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def run(command, **kwargs):
    subprocess.run(command, check=True, **kwargs)


def validate(args):
    for repo, revision in ((args.candidate, args.commit), (args.trusted, args.revision)):
        SHARED["check_revision"](repo, revision)
        if SHARED["git"](repo, "status", "--porcelain", "--untracked-files=all"):
            raise SystemExit(f"{repo}: expected clean checkout")
    if args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
        raise SystemExit("expected checkout must be separate")
    if args.commit == args.revision:
        raise SystemExit("expected and candidate revisions must differ")
    if Path(__file__).resolve() != args.trusted / HERE / "check.py":
        raise SystemExit("run this verifier from the pinned expected checkout")
    git = SHARED["git"]
    providers = tuple(f"lean/Proofs/{name}.lean" for name in PROVIDERS)
    prior = git(args.candidate, "diff", "--name-only", "--diff-filter=A",
                PRIOR_EXPECTED, PRIOR_CANDIDATE, "--", "lean/Proofs").splitlines()
    if len(prior) != 1304:
        raise SystemExit("unexpected previously verified provider set")
    if git(args.trusted, "ls-tree", args.revision, *providers, *prior):
        raise SystemExit("candidate provider source exists in the reviewed checkout")
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", PRIOR_CANDIDATE, args.commit, "--", *prior])
    excluded = [f":(exclude){path}" for path in (*providers, *prior)]
    excluded.extend(SHARED["later_provider_exclusions"](args.candidate, args.revision, args.commit))
    if not {f"lean/Proofs/{name}.lean" for group in SUPPORT for name in group} <= set(prior):
        raise SystemExit("unregistered helper source")
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", args.revision,
         args.commit, "--", ".", *excluded])
    if (args.trusted / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.29.1":
        raise SystemExit("unexpected toolchain registration")
    return tuple(Path(path).stem for path in prior)


def check(args, root):
    prior = validate(args)
    lean = Path(shutil.which("lean")).resolve()
    if not output([str(lean), "--version"]).startswith("Lean (version 4.29.1,"):
        raise SystemExit("unexpected Lean binary")
    run(["lake", "build", *BASELINE], cwd=args.trusted)
    baseline_path = output(["lake", "env", "printenv", "LEAN_PATH"], cwd=args.trusted)
    project_artifacts = args.trusted / ".lake/build/lib/lean"
    image = output(args.docker + ["build", "--quiet", str(args.trusted / "platform/linux")]).splitlines()[-1]
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", image):
        raise SystemExit("unexpected artifact verifier image identity")
    modules = root / "modules"
    staged_source = root / "candidate"

    def sandbox(lean_path, root_mode="ro", writable=None):
        mounts = ["-w", str(root), "-v", f"{root}:{root}:{root_mode}",
                  "-v", f"{args.trusted}:{args.trusted}:ro",
                  "-v", f"{lean.parent.parent}:{lean.parent.parent}:ro"]
        if writable is not None:
            mounts += ["-v", f"{writable}:{writable}:rw"]
        return args.docker + [
            "run", "--rm", "--network", "none", "--read-only", "--tmpfs", "/tmp:mode=1777",
            "--user", f"{os.getuid()}:{os.getgid()}", "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
            *mounts, image, "env", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin", "LEAN_NUM_THREADS=2",
        ]

    # Lean resolves module prefixes through the first matching project directory.
    # Populate that directory with the reviewed prerequisites before the overlay.
    for area in ("Reference", "Models", "Requirements", "Proofs", "EthLib"):
        source = project_artifacts / area
        if source.is_dir():
            shutil.copytree(source, modules / area)
        else:
            (modules / area).mkdir(parents=True, exist_ok=True)
    module_path = f"{modules}:{baseline_path}"
    compiler = sandbox(module_path, "rw") + [str(lean), "--tstack=400000", "-DwarningAsError=true"]

    source_root = args.trusted / "lean"

    def compile_reviewed(module):
        run(compiler + [f"--root={source_root}", "-o", str(modules / f"{module}.olean"),
                        str(source_root / f"{module}.lean")])

    def layers(groups, compile_one):
        with ThreadPoolExecutor(max_workers=min(os.cpu_count() or 2, 4)) as workers:
            for group in groups:
                list(workers.map(compile_one, group))

    layers(EXPECTED, compile_reviewed)
    expected_roots = [module.replace("/", ".") for group in EXPECTED for module in group]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for path in [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]:
        for pattern in ["FanoutClearTopic*.olean*", *(f"{name}.olean*" for name in prior)]:
            if list((path / "Proofs").glob(pattern)):
                raise SystemExit(f"unexpected provider artifact in expected closure: {pattern}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    run(reviewed + ["--run", str(import_audit), *expected_roots, "--forbidden",
                    *(f"Proofs.{name}" for name in prior)])
    run(reviewed + ["--run", str(args.trusted / HERE / "ReferenceVectors.lean")])

    exported = output(reviewed + ["--run", str(export_source)])
    args.export.write_text(json.dumps(json.loads(exported), sort_keys=True) + "\n")

    def compile_candidate(filename):
        candidate = staged_source / "Proofs" / f"{filename}.lean"
        candidate.parent.mkdir(parents=True, exist_ok=True)
        path = f"lean/Proofs/{filename}.lean"
        candidate.write_bytes(subprocess.check_output(["git", "-C", str(args.candidate), "show",
                                                      f"{args.commit}:{path}"]))
        emitted = root / f"emitted-{filename}"
        emitted.mkdir()
        artifact = emitted / f"{filename}.olean"
        run(sandbox(module_path, writable=emitted) + audit + [
            "-DwarningAsError=true", f"--root={staged_source}", "-o", str(artifact), str(candidate),
        ])
        if set(emitted.iterdir()) != {artifact} or not stat.S_ISREG(artifact.lstat().st_mode):
            raise SystemExit(f"unexpected candidate artifact from {filename}")
        shutil.copyfile(artifact, modules / "Proofs" / artifact.name)

    layers(SUPPORT, compile_candidate)
    layers(SUBMISSION, compile_candidate)

    def check_isa(isa):
        filename = f"FanoutClearTopic{isa}"
        prefix = f"Libp2p.FanoutClearTopic.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}Equal"
        leaf = {"ARM64": "executes", "X86_64": "executes", "RISCV64": "closed_refinement"}[isa]
        check = output(reviewed + [
            "--run", str(args.trusted / CHECKS / "lean/CheckARM64Equal.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements",
            f"Libp2p.PeerTopicAt.{isa}.{leaf}",
        ])
        print(next(line for line in check.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
        run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                        proof_module, theorem])

    with ThreadPoolExecutor(max_workers=3) as workers:
        list(workers.map(check_isa, ARCHITECTURES))
    print(f"candidate {args.commit}\nexpected {args.revision}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--trusted", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--export", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--docker", nargs="+", default=["docker"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="fanout-clear-topic-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
