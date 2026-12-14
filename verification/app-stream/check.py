#!/usr/bin/env python3
"""Check the application stream lookup Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/app-stream")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "8e81e5c401e0801d4fb929e7380ce9aafbe25af0"
PRIOR_CANDIDATE = "47d7be4b12c44f09367369b07b28aa1a9802e0ea"
# Load the pinned lookup proofs only after the independent import audit and byte export.
SUPPORT = (
    ("KeepOutboundRISCV64Decode", "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings",),
    ("KeepOutboundRISCV64Fetch", "QStreamOfRISCV64Fetch",),
    ("QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps",),
    ("QStreamOfRISCV64Support",),
    ("KeepOutboundRISCV64Boundary",),
    ("KeepOutboundRISCV64Scalar",),
    ("KeepOutboundRISCV64Steps",),
    ("KeepOutboundRISCV64Access",),
    ("KeepOutboundRISCV64Memory",),
    ("KeepOutboundRISCV64BranchOps",),
)
EXPECTED = (
    ("Models/AppStreamARM64", "Models/AppStreamRISCV64", "Models/AppStreamX86_64", "Reference/AppStream",
     "Reference/KeepOutbound", "Reference/QStreamBind",),
    ("Reference/QStreamOf", "Requirements/AppStreamARM64", "Requirements/AppStreamRISCV64",
     "Requirements/AppStreamX86_64", "Requirements/KeepOutboundRISCV64",),
    ("Requirements/AppStreamARM64Equal", "Requirements/AppStreamRISCV64Equal",
     "Requirements/AppStreamX86_64Equal", "Requirements/QStreamOfRISCV64",),
    ("Models/QStreamOfRISCV64Schedule",),
)
SUBMISSION = (
    ("AppStreamARM64Frame", "AppStreamPublic", "AppStreamRISCV64Decode", "AppStreamX86_64Steps",),
    ("AppStreamARM64Call", "AppStreamARM64Effects", "AppStreamARM64Setup", "AppStreamRISCV64Fetch",
     "AppStreamX86_64Locality", "AppStreamX86_64Setup",),
    ("AppStreamARM64Memory", "AppStreamARM64Public", "AppStreamRISCV64Boundary", "AppStreamX86_64Call",
     "AppStreamX86_64Schedule",),
    ("AppStreamARM64Resume", "AppStreamRISCV64Locality", "AppStreamX86_64Memory",),
    ("AppStreamARM64Filter", "AppStreamRISCV64Setup", "AppStreamX86_64Public", "AppStreamX86_64Resume",),
    ("AppStreamARM64Finish", "AppStreamRISCV64Invoke", "AppStreamX86_64Filter",),
    ("AppStreamARM64Concurrency", "AppStreamARM64Execution", "AppStreamRISCV64Call", "AppStreamX86_64Path",),
    ("AppStreamARM64Serial", "AppStreamRISCV64Resume", "AppStreamX86_64Finish",),
    ("AppStreamARM64Properties", "AppStreamRISCV64Control", "AppStreamX86_64Footprint",),
    ("AppStreamARM64Equal", "AppStreamRISCV64Scalar", "AppStreamX86_64Equal",),
    ("AppStreamRISCV64Fields",),
    ("AppStreamRISCV64Epilogue", "AppStreamRISCV64Filter", "AppStreamRISCV64Output",
     "AppStreamRISCV64Properties", "AppStreamRISCV64Schedule",),
    ("AppStreamRISCV64Execution",),
    ("AppStreamRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+X86.Effects", "+X86.Theorems",
    "Models.HandleRISCV64Schedule",
    "Models.KeepOutboundRISCV64",
    "Models.ListOutboundRISCV64Schedule",
    "Models.MplexHeaderARM64",
    "Models.MplexHeaderRISCV64",
    "Models.MplexHeaderX86_64",
    "Models.MuxRstRISCV64RAM",
    "Models.QStreamOfRISCV64",
    "Models.RISCV64Placement",
    "Models.StreamARM64",
    "Models.StreamRISCV64",
    "Models.StreamX86_64",
    "Models.VarintLengthRISCV64",
    "Proofs.Baseline",
    "Proofs.HandleRISCV64Boundary",
    "Proofs.HandleRISCV64Interleavings",
    "Proofs.HandleRISCV64Steps",
    "Proofs.MplexHeaderRISCV64",
    "Proofs.MplexHeaderRISCV64Boundary",
    "Proofs.MplexHeaderRISCV64Frame",
    "Proofs.RISCV64LinuxRAM",
    "Proofs.ShellAddressRISCV64Operands",
    "Proofs.ShellPollSetRISCV64Boundary",
    "Proofs.ShellPollSetRISCV64RAM",
    "Proofs.ShellRoomRISCV64Steps",
    "Proofs.ShellSizeARM64Steps",
    "Proofs.ShellSizeRISCV64Steps",
    "Proofs.SlotARM64Concurrency",
    "Proofs.SlotReference",
    "Proofs.StreamARM64Concurrency",
    "Proofs.StreamARM64Equal",
    "Proofs.StreamARM64Return",
    "Proofs.StreamARM64Setup",
    "Proofs.StreamRISCV64Boundary",
    "Proofs.StreamRISCV64Equal",
    "Proofs.StreamRISCV64Setup",
    "Proofs.StreamX86_64Equal",
    "Proofs.StreamX86_64Memory",
    "Proofs.StreamX86_64Properties",
    "Proofs.StreamX86_64Schedule",
    "Proofs.VarintLengthRISCV64Concurrency",
    "Proofs.VarintLengthRISCV64Fetch",
    "Proofs.VarintLengthRISCV64Output",
    "Proofs.WakeAtRISCV64RAM",
    "Reference.Stream",
    "Reference.StreamAt",
    "Requirements.SlotRISCV64Equal",
    "Requirements.StreamARM64Equal",
    "Requirements.StreamRISCV64Equal",
    "Requirements.StreamX86_64Equal",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.AppStream" then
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
    if len(prior) != 1112:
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
        for pattern in ["AppStream*.olean*", *(f"{name}.olean*" for name in prior)]:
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
        filename = f"AppStream{isa}Equal"
        prefix = f"Libp2p.AppStream.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        leaf = "traced_execution" if isa == "RISCV64" else "equal"
        for claim, statement, checker in (
            (theorem, "requirements", CHECKS / "lean/CheckARM64Equal.lean"),
            (f"{prefix}.placement_equal", "PlacementClaim", Path("verification/mplex-header/CheckPlacement.lean")),
        ):
            check = output(reviewed + [
                "--run", str(args.trusted / checker), proof_module, expected_module, claim,
                f"{prefix}.{statement}", f"Libp2p.Stream.{isa}.{leaf}",
            ])
            print(next(line for line in check.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
            run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                            proof_module, claim])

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
    with tempfile.TemporaryDirectory(prefix="app-stream-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
