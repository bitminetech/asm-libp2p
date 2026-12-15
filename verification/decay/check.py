#!/usr/bin/env python3
"""Check the binary64 scoring decay equal theorems against an independently pinned closure."""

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

HERE = Path("verification/decay")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = (
    "DecayRounding", "DecayARM64Rounding", "DecayARM64Numerics",
    "DecayARM64", "DecayARM64Concurrency", "DecayARM64Equal",
    "DecayX86_64Rounding", "DecayX86_64Encoding", "DecayX86_64Numerics",
    "DecayX86_64Steps", "DecayX86_64Values", "DecayX86_64",
    "DecayX86_64Concurrency", "DecayX86_64Equal",
    "DecayRISCV64Decode", "DecayRISCV64Fetch", "DecayRISCV64Expansion", "DecayRISCV64Retire",
    "RISCV64FFlags", "DecayRISCV64Boundary", "DecayRISCV64Control", "DecayRISCV64Scalar",
    "DecayRISCV64Public", "DecayRISCV64Registers", "DecayRISCV64Refine", "DecayRISCV64Schedule",
    "DecayRISCV64Invariants", "DecayRISCV64Loads", "DecayRISCV64Middle", "DecayRISCV64Tail",
    "DecayRISCV64Numerics", "DecayRISCV64Fields", "DecayRISCV64Segments", "DecayRISCV64Normalize",
    "DecayRISCV64Threshold", "DecayRISCV64Special", "DecayRISCV64Finite", "DecayRISCV64Shift",
    "DecayRISCV64Tininess", "DecayRISCV64RoundBits", "DecayRISCV64Scan", "DecayRISCV64Quantum",
    "DecayRISCV64Discard", "DecayRISCV64Pack", "DecayRISCV64RoundMath", "DecayRISCV64Nonzero",
    "DecayRISCV64Call", "DecayRISCV64Equal",
)
EXPECTED_MODULES = (
    "Reference/Decay", "Models/DecayImage", "Models/RISCV64FFlags",
    *(f"Models/Decay{isa}" for isa in ARCHITECTURES),
    "Models/DecayRISCV64Scalar",
    *(f"Requirements/Decay{isa}" for isa in ARCHITECTURES),
    *(f"Requirements/Decay{isa}Equal" for isa in ARCHITECTURES),
)
BASELINE = (
    "Proofs.Baseline", "Proofs.VarintLengthARM64Concurrency",
    "Proofs.VarintLengthX86_64Concurrency", "Proofs.VarintLengthRISCV64Concurrency",
    "Proofs.VarintLengthRISCV64Output", "+Models.YamuxHeaderRISCV64", "+X86.Effects",
)
PRIOR_EXPECTED = "fed7c4352e537a7d1a6bf340490e3b517804fc52"
PRIOR_CANDIDATE = "53865755955fc6211a840da3275c13b588e2a721"
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := (args.takeWhile (· != "--forbidden")).toArray.map fun module => { module := module.toName }
  let additional := (args.dropWhile (· != "--forbidden")).drop 1
  let env ← importModules roots {} (loadExts := false)
  for module in env.header.moduleNames do
    if additional.contains module.toString || module.toString.startsWith "Proofs.Decay" ||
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
    prior = git(args.candidate, "diff", "--name-only", "--diff-filter=A",
                PRIOR_EXPECTED, PRIOR_CANDIDATE, "--", "lean/Proofs").splitlines()
    if len(prior) != 525:
        raise SystemExit("unexpected previously verified provider set")
    if git(args.trusted, "ls-tree", args.revision, *providers, *prior):
        raise SystemExit("candidate provider source exists in the reviewed checkout")
    relocated = set(SHARED["p7_relocated_providers"](args.candidate, args.revision, args.commit))
    unchanged_prior = [path for path in prior if path not in relocated]
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", PRIOR_CANDIDATE, args.commit, "--", *unchanged_prior])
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
                if prerequisite and name == "DecayX86_64Encoding":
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
        for pattern in ["Decay*.olean*", "RISCV64FFlags.olean*", *(f"{name}.olean*" for name in prior)]:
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
            "-DwarningAsError=true", f"--root={staged_source}", "-o", str(artifact), str(candidate),
        ])
        if set(emitted.iterdir()) != {artifact} or not stat.S_ISREG(artifact.lstat().st_mode):
            raise SystemExit(f"unexpected candidate artifact from {filename}")
        shutil.copyfile(artifact, modules / "Proofs" / artifact.name)

    per_isa(PROVIDERS, compile_provider)

    def audit_isa(isa):
        filename = f"Decay{isa}Equal"
        prefix = f"Libp2p.Decay.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="decay-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
