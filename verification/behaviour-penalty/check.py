#!/usr/bin/env python3
"""Check the binary64 behaviour penalty equal theorems against an independently pinned closure."""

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

HERE = Path("verification/behaviour-penalty")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = (
    "BehaviourPenaltyRounding",
    "BehaviourPenaltyUnits",
    "BehaviourPenaltyARM64Dyadic",
    "BehaviourPenaltyARM64AddAlignment",
    "BehaviourPenaltyARM64Sticky",
    "BehaviourPenaltyARM64Far",
    "BehaviourPenaltyARM64Add",
    "BehaviourPenaltyARM64Steps",
    "BehaviourPenaltyARM64Execution",
    "BehaviourPenaltyARM64Concurrency",
    "BehaviourPenaltyARM64Conversion",
    "BehaviourPenaltyARM64Equal",
    "BehaviourPenaltyRISCV64Jam",
    "BehaviourPenaltyRISCV64Finish",
    "BehaviourPenaltyRISCV64RoundLeaf",
    "BehaviourPenaltyRISCV64AlignWord",
    "BehaviourPenaltyRISCV64AlignPath",
    "BehaviourPenaltyRISCV64AlignmentMath",
    "BehaviourPenaltyRISCV64Arithmetic",
    "BehaviourPenaltyRISCV64Decode",
    "BehaviourPenaltyRISCV64Fetch",
    "BehaviourPenaltyRISCV64Retire",
    "BehaviourPenaltyRISCV64Scalar",
    "BehaviourPenaltyRISCV64Boundary",
    "BehaviourPenaltyRISCV64Registers",
    "BehaviourPenaltyRISCV64Control",
    "BehaviourPenaltyRISCV64Refine",
    "BehaviourPenaltyRISCV64Schedule",
    "BehaviourPenaltyRISCV64Invariants",
    "BehaviourPenaltyRISCV64Loads",
    "BehaviourPenaltyRISCV64Middle",
    "BehaviourPenaltyRISCV64Tail",
    "BehaviourPenaltyRISCV64Call",
    "BehaviourPenaltyRISCV64Normalize",
    "BehaviourPenaltyRISCV64CountRound",
    "BehaviourPenaltyRISCV64CountPath",
    "BehaviourPenaltyRISCV64Fields",
    "BehaviourPenaltyRISCV64Entry",
    "BehaviourPenaltyRISCV64SumNormalize",
    "BehaviourPenaltyRISCV64RoundedPath",
    "BehaviourPenaltyRISCV64FinitePath",
    "BehaviourPenaltyRISCV64Sort",
    "BehaviourPenaltyRISCV64FiniteReference",
    "BehaviourPenaltyRISCV64Numeric",
    "BehaviourPenaltyRISCV64PublicTrace",
    "BehaviourPenaltyRISCV64Equal",
    "BehaviourPenaltyX86_64Conversion",
    "BehaviourPenaltyX86_64AddRound",
    "BehaviourPenaltyX86_64AddAlign",
    "BehaviourPenaltyX86_64Add",
    "BehaviourPenaltyX86_64Steps",
    "BehaviourPenaltyX86_64Execution",
    "BehaviourPenaltyX86_64Concurrency",
    "BehaviourPenaltyX86_64CountState",
    "BehaviourPenaltyX86_64Numeric",
    "BehaviourPenaltyX86_64Equal",
)
EXPECTED_MODULES = (
    "Reference/BehaviourPenalty", "Models/RISCV64FFlags",
    *(f"Models/BehaviourPenalty{isa}" for isa in ARCHITECTURES),
    "Models/BehaviourPenaltyRISCV64Scalar",
    *(f"Requirements/BehaviourPenalty{isa}" for isa in ARCHITECTURES),
    "Requirements/BehaviourPenaltyRISCV64Execution",
    *(f"Requirements/BehaviourPenalty{isa}Equal" for isa in ARCHITECTURES),
)
BASELINE = (
    "Proofs.Baseline", "Proofs.VarintLengthARM64Concurrency",
    "Proofs.VarintLengthX86_64Concurrency", "Proofs.VarintLengthRISCV64Concurrency",
    "Proofs.VarintLengthRISCV64Output", "+Models.YamuxHeaderRISCV64", "+X86.Effects",
    "Proofs.RISCV64LinuxRAM", "Proofs.RoomRISCV64Steps",
    "Proofs.ShellSizeRISCV64Steps", "Proofs.ShellSizeX86_64Steps",
    "Proofs.VarintGetRISCV64Steps", "+X86.SoftFloat", "+Arm64.Trusted.ISA.Float",
    "+Models.YamuxHeaderX86_64Trace", "Models.VarintLengthX86_64Trace",
    "Models.RISCV64Placement", "+X86.Semantics", "+X86.Theorems",
)
PRIOR_PAIRS = (
    ("6beeee128fc2d3e7e0fdd14a45bbda040d04e0fc", "56cd861ab39b10cdc59d11b74e8d1f191367bdb4", 456),
    ("cc299a08e99fd5a7a87d86c0d34a3398a0089fc0", "1ef7f713bc8833ddf25ff82d274680d2537728fb", 573),
)
# Exact reusable numerical and architectural proof source from 1ef7f713.
PREREQUISITES = (
    ("Reference/Decay", "b0314c92ba44f7b3cb274c488fd1211cc86103f2"),
    ("Proofs/DecayRounding", "5915ede7f5b6cf41df1198c2b031cbd48b194eb1"),
    ("Proofs/DecayARM64Rounding", "a24fee1435b34eb1b282f4bed92e4f3ff01a10c3"),
    ("Proofs/DecayX86_64Rounding", "4afc205548c51446e727e8dd0b1b64cb7a342336"),
    ("Proofs/DecayX86_64Encoding", "d9fa150825d6b9865220d34a2c7b41f195892b03"),
    ("Proofs/RISCV64FFlags", "9ee5097e5bab55ac565eed416585518b05fa98cf"),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.BehaviourPenalty" ||
        module == `Proofs.RISCV64FFlags then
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
    for prior_expected, prior_candidate, count in reversed(PRIOR_PAIRS):
        checks = (
            (args.trusted, prior_expected, args.revision),
            (args.candidate, prior_candidate, args.commit),
        )
        if all(subprocess.call(["git", "-C", str(repo), "merge-base", "--is-ancestor", base, head],
                               stderr=subprocess.DEVNULL) == 0 for repo, base, head in checks):
            break
    else:
        raise SystemExit("no registered independent and candidate base pair")
    prior = git(args.candidate, "diff", "--name-only", "--diff-filter=A",
                prior_expected, prior_candidate, "--", "lean/Proofs").splitlines()
    if len(prior) != count:
        raise SystemExit("unexpected previously verified provider set")
    for module, digest in PREREQUISITES:
        path = args.trusted / HERE / "prerequisites" / f"{module}.lean"
        if output(["git", "hash-object", str(path)]) != digest:
            raise SystemExit(f"unexpected reviewed prerequisite bytes: {module}")
    if git(args.trusted, "ls-tree", args.revision, *providers, *prior):
        raise SystemExit("candidate provider source exists in the reviewed checkout")
    relocated = set(SHARED["p7_relocated_providers"](args.candidate, args.revision, args.commit))
    unchanged_prior = [path for path in prior if path not in relocated]
    SHARED["check_prior_providers"](args.candidate, prior_candidate, args.commit, unchanged_prior)
    excluded = [f":(exclude){path}" for path in (*providers, *prior)]
    excluded.extend(SHARED["later_provider_exclusions"](args.candidate, args.revision, args.commit))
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
            *mounts, image, "env", "LEAN_NUM_THREADS=2", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin",
        ]

    # Lean resolves module prefixes through the first matching project directory.
    # Populate that directory with the reviewed prerequisites before the overlay.
    for area in ("Reference", "Models", "Requirements", "Proofs"):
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

    def per_isa(names, compile_one):
        def lane(name):
            return next((isa for isa in ARCHITECTURES if isa in name), None)

        for name in names:
            if lane(name) is None:
                compile_one(name)

        def build(isa, prerequisite=None):
            for name in names:
                if lane(name) != isa:
                    continue
                if prerequisite and name == "BehaviourPenaltyX86_64AddAlign":
                    prerequisite.result()
                compile_one(name)

        with ThreadPoolExecutor(max_workers=3) as pool:
            arm = pool.submit(build, "ARM64")
            x86 = pool.submit(build, "X86_64", arm)
            rv = pool.submit(build, "RISCV64")
            for job in (arm, x86, rv):
                job.result()

    per_isa(EXPECTED_MODULES, compile_reviewed)
    expected_roots = [module.replace("/", ".") for module in EXPECTED_MODULES]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for path in [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]:
        for pattern in ["BehaviourPenalty*.olean*", "RISCV64FFlags.olean*", *(f"{name}.olean*" for name in prior)]:
            if list((path / "Proofs").glob(pattern)):
                raise SystemExit(f"unexpected provider artifact in expected closure: {pattern}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    run(reviewed + ["--run", str(import_audit), *expected_roots, "--forbidden",
                    *(f"Proofs.{name}" for name in prior)])
    run(reviewed + ["-DwarningAsError=true",
                    str(args.trusted / "verification/riscv64-fflags/CheckBinding.lean")])
    exported = output(reviewed + ["--run", str(export_source)])
    args.export.write_text(json.dumps(json.loads(exported), sort_keys=True) + "\n")
    reviewed_source = args.trusted / HERE / "prerequisites"
    for module, _ in PREREQUISITES:
        run(compiler + [f"--root={reviewed_source}", "-o", str(modules / f"{module}.olean"),
                        str(reviewed_source / f"{module}.lean")])

    def compile_provider(filename):
        candidate = staged_source / "Proofs" / f"{filename}.lean"
        candidate.parent.mkdir(parents=True, exist_ok=True)
        path = f"lean/Proofs/{filename}.lean"
        candidate.write_bytes(subprocess.check_output(["git", "-C", str(args.candidate), "show",
                                                      f"{args.commit}:{path}"]))
        emitted = root / f"emitted-{filename}"
        emitted.mkdir()
        artifact = emitted / f"{filename}.olean"
        run(sandbox(module_path, writable=emitted) + audit + [
            "-DwarningAsError=true", "-Dexponentiation.threshold=2100", "-Dlinter.unusedSimpArgs=false", f"--root={staged_source}", "-o", str(artifact), str(candidate),
        ])
        if set(emitted.iterdir()) != {artifact} or not stat.S_ISREG(artifact.lstat().st_mode):
            raise SystemExit(f"unexpected candidate artifact from {filename}")
        shutil.copyfile(artifact, modules / "Proofs" / artifact.name)

    per_isa(PROVIDERS, compile_provider)

    def audit_isa(isa):
        filename = f"BehaviourPenalty{isa}Equal"
        prefix = f"Libp2p.BehaviourPenalty.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        check = output(reviewed + [
            "--run", str(args.trusted / CHECKS / "lean/CheckARM64Equal.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements",
        ])
        print(next(line for line in check.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
        run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                        proof_module, theorem])
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(audit_isa, ARCHITECTURES))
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
    with tempfile.TemporaryDirectory(prefix="behaviour-penalty-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
