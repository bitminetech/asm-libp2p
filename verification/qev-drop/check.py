#!/usr/bin/env python3
"""Check the QUIC event removal Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/qev-drop")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "4b0fbb6566a0b0bc557f77fc389be21563b3f167"
PRIOR_CANDIDATE = "454d147fcbcf33ecfdd05e2dd0c37cc8b2fc6d87"
# Load the pinned copy proofs only after the independent import audit and byte export.
SUPPORT = (
    ("KeepOutboundRISCV64Decode", "QCloseX86_64Steps", "QEventRISCV64Decode", "QEventRISCV64Interleavings",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings",),
    ("KeepOutboundRISCV64Fetch", "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch",),
    ("QEventRISCV64Boundary", "QEventRISCV64Steps", "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps",),
    ("QEventRISCV64Support", "QStreamOfRISCV64Support",),
    ("KeepOutboundRISCV64Boundary",),
    ("KeepOutboundRISCV64Scalar",),
    ("KeepOutboundRISCV64Steps",),
    ("KeepOutboundRISCV64Access",),
    ("KeepOutboundRISCV64Memory",),
    ("KeepOutboundRISCV64BranchOps",),
)
EXPECTED = (
    ("Reference/KeepOutbound", "Reference/QEvDrop", "Reference/QStreamBind",),
    ("Models/QEvDropARM64", "Models/QEvDropRISCV64", "Models/QEvDropX86_64", "Reference/QStreamOf",
     "Requirements/KeepOutboundRISCV64",),
    ("Requirements/QEvDropARM64", "Requirements/QEvDropRISCV64", "Requirements/QEvDropX86_64",
     "Requirements/QStreamOfRISCV64",),
    ("Models/QStreamOfRISCV64Schedule", "Requirements/QEvDropARM64Equal",
     "Requirements/QEvDropRISCV64Equal", "Requirements/QEvDropX86_64Equal",),
)
SUBMISSION = (
    ("QEvDropARM64Scan", "QEvDropARM64Trace", "QEvDropRISCV64Decode", "QEvDropX86_64Setup",),
    ("QEvDropARM64Copy", "QEvDropARM64ScanPath", "QEvDropRISCV64Fetch", "QEvDropX86_64Scan",),
    ("QEvDropARM64ScanTrace", "QEvDropARM64Setup", "QEvDropRISCV64Boundary", "QEvDropX86_64Prepare",),
    ("QEvDropARM64Prepare", "QEvDropRISCV64Locality", "QEvDropX86_64Copy",),
    ("QEvDropARM64EnterCopy", "QEvDropRISCV64Setup", "QEvDropX86_64Enter",),
    ("QEvDropARM64Serial", "QEvDropRISCV64Init", "QEvDropX86_64Invoke",),
    ("QEvDropARM64Return", "QEvDropRISCV64Control", "QEvDropX86_64Reference",),
    ("QEvDropARM64ABI", "QEvDropARM64Reference", "QEvDropRISCV64Body", "QEvDropX86_64Return",),
    ("QEvDropARM64Control", "QEvDropRISCV64Scan", "QEvDropX86_64Serial",),
    ("QEvDropARM64Access", "QEvDropRISCV64Frame", "QEvDropX86_64Access", "QEvDropX86_64Effects",),
    ("QEvDropARM64Locality", "QEvDropRISCV64Edges", "QEvDropX86_64Locality",),
    ("QEvDropARM64Schedule", "QEvDropRISCV64Stage", "QEvDropX86_64Schedule",),
    ("QEvDropARM64Equal", "QEvDropRISCV64Ready", "QEvDropX86_64Equal",),
    ("QEvDropRISCV64CopyBoundary",),
    ("QEvDropRISCV64Invoke",),
    ("QEvDropRISCV64Reference",),
    ("QEvDropRISCV64Finish",),
    ("QEvDropRISCV64Schedule", "QEvDropRISCV64Unique",),
    ("QEvDropRISCV64Access", "QEvDropRISCV64Trace",),
    ("QEvDropRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+X86.Effects", "+X86.Theorems",
    "Models.HandleRISCV64",
    "Models.KeepOutboundRISCV64",
    "Models.ListOutboundRISCV64Schedule",
    "Models.MuxRstRISCV64RAM",
    "Models.QEventRISCV64",
    "Models.QEventRISCV64Schedule",
    "Models.QStreamOfRISCV64",
    "Models.RISCV64Placement",
    "Models.VarintLengthRISCV64",
    "Models.VarintLengthX86_64Trace",
    "Proofs.Baseline",
    "Proofs.CopyARM64Equal",
    "Proofs.CopyARM64Schedule",
    "Proofs.CopyARM64TraceBounds",
    "Proofs.CopyRISCV64Equal",
    "Proofs.CopyRISCV64Schedule",
    "Proofs.CopyRISCV64TraceBounds",
    "Proofs.CopyX86_64Equal",
    "Proofs.HandleRISCV64Boundary",
    "Proofs.MplexHeader",
    "Proofs.MplexHeaderARM64",
    "Proofs.MplexHeaderRISCV64",
    "Proofs.MplexHeaderRISCV64Boundary",
    "Proofs.MplexHeaderRISCV64Frame",
    "Proofs.MplexHeaderX86_64",
    "Proofs.RISCV64LinuxRAM",
    "Proofs.ShellAddressRISCV64Operands",
    "Proofs.ShellPollSetRISCV64Boundary",
    "Proofs.ShellPollSetRISCV64RAM",
    "Proofs.ShellRoomRISCV64Steps",
    "Proofs.ShellSizeRISCV64Steps",
    "Proofs.VarintLengthARM64",
    "Proofs.VarintLengthRISCV64Concurrency",
    "Proofs.VarintLengthRISCV64Fetch",
    "Proofs.VarintLengthRISCV64Output",
    "Proofs.VarintLengthX86_64Concurrency",
    "Proofs.WakeAtRISCV64RAM",
    "Reference.Copy",
    "Reference.QEvent",
    "Reference.StreamAt",
    "Requirements.CopyARM64Equal",
    "Requirements.CopyRISCV64Equal",
    "Requirements.CopyX86_64Equal",
    "Requirements.QCloseX86_64",
    "Requirements.QEventRISCV64",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.QEvDrop" then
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
    if len(prior) != 1251:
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
        for pattern in ["QEvDrop*.olean*", *(f"{name}.olean*" for name in prior)]:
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
        filename = f"QEvDrop{isa}Equal"
        prefix = f"Libp2p.QEvDrop.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        leaf = {"ARM64": "runPayload", "X86_64": "invokeReference", "RISCV64": "invoke_reference"}[isa]
        check = output(reviewed + [
            "--run", str(args.trusted / CHECKS / "lean/CheckARM64Equal.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements",
            f"Libp2p.Copy.{isa}.{leaf}",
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
    with tempfile.TemporaryDirectory(prefix="qev-drop-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
