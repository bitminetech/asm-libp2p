#!/usr/bin/env python3
"""Check the forward byte copy equal theorems against an independently pinned closure."""

import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import stat
import subprocess
import tempfile

HERE = Path("verification/copy")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = (
    "Copy",
    "CopyARM64Steps",
    "CopyARM64Trace",
    "CopyARM64Loop",
    "CopyARM64Memory",
    "CopyARM64Finish",
    "CopyARM64Frame",
    "CopyARM64Entry",
    "CopyARM64Validate",
    "CopyARM64Plan",
    "CopyARM64Call",
    "CopyARM64Locality",
    "CopyARM64Schedule",
    "CopyARM64ScheduledCall",
    "CopyLayout",
    "CopyARM64Rights",
    "CopyARM64TraceBounds",
    "CopyARM64Equal",
    "CopyX86_64Steps",
    "CopyX86_64Trace",
    "CopyX86_64AccessBasic",
    "CopyX86_64Loop",
    "CopyX86_64Finish",
    "CopyX86_64Entry",
    "CopyX86_64Guards",
    "CopyX86_64Room",
    "CopyX86_64Validate",
    "CopyX86_64Frame",
    "CopyX86_64Access",
    "CopyX86_64Call",
    "CopyX86_64Memory",
    "CopyX86_64Shadow",
    "CopyX86_64Locality",
    "CopyX86_64Schedule",
    "CopyX86_64Bounds",
    "CopyX86_64Equal",
    "CopyRISCV64Decode",
    "CopyRISCV64Scalar",
    "CopyRISCV64Fetch",
    "CopyRISCV64Branches",
    "CopyRISCV64Memory",
    "CopyRISCV64Retire",
    "CopyRISCV64RAM",
    "CopyRISCV64Registers",
    "CopyRISCV64Transfer",
    "CopyRISCV64Path",
    "CopyRISCV64LoopTail",
    "CopyRISCV64Trace",
    "CopyRISCV64LoopMemory",
    "CopyRISCV64Boundary",
    "CopyRISCV64Locality",
    "CopyRISCV64LocalTransfer",
    "CopyRISCV64LocalScalar",
    "CopyRISCV64LocalPath",
    "CopyRISCV64Schedule",
    "CopyRISCV64FramedSteps",
    "CopyRISCV64Descriptor",
    "CopyRISCV64Pointers",
    "CopyRISCV64Validate",
    "CopyRISCV64FramedTransfer",
    "CopyRISCV64Payload",
    "CopyRISCV64ByteLoop",
    "CopyRISCV64WordLoop",
    "CopyRISCV64Execute",
    "CopyRISCV64Call",
    "CopyRISCV64Reference",
    "CopyRISCV64TraceBounds",
    "CopyRISCV64ScheduledCall",
    "CopyRISCV64Equal",
)
EXPECTED_MODULES = (
    "Reference/Copy",
    "Models/Copy",
    "Models/CopyARM64",
    "Models/CopyARM64Trace",
    "Models/CopyARM64Contract",
    "Requirements/CopyARM64Equal",
    "Models/CopyX86_64",
    "Models/CopyX86_64Access",
    "Models/CopyX86_64Contract",
    "Requirements/CopyX86_64Equal",
    "Models/CopyRISCV64",
    "Models/CopyRISCV64Contract",
    "Requirements/CopyRISCV64Equal",
)
BASELINE = (
    "+Arm64.Trusted.ISA.Semantics",
    "+X86.Semantics",
    "Models.RISCV64Placement",
    "Models.VarintLengthARM64",
    "Models.VarintLengthRISCV64",
    "Models.VarintPutX86_64",
    "Proofs.Baseline",
    "Proofs.RISCV64LinuxRAM",
    "Proofs.RISCV64LinuxRAMData",
    "Proofs.VarintLengthARM64",
    "Proofs.VarintLengthARM64Concurrency",
    "Proofs.VarintLengthRISCV64Concurrency",
    "Proofs.VarintLengthRISCV64Fetch",
    "Proofs.VarintLengthX86_64",
    "Proofs.VarintPutRISCV64RAM",
    "Proofs.VarintPutX86_64",
    "Proofs.VarintPutX86_64Concurrency",
)
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  for module in env.header.moduleNames do
    if module.toString.startsWith "Proofs.Copy" then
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
    fixed = [".gitmodules", "lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
             "platform", "tests/runner", "tests/verification", "tests/verify",
             "verification", "docs/models/copy.md", "docs/reference/node.md", "asm",
             ".github/workflows"]
    providers = [f":(exclude)lean/Proofs/{name}.lean" for name in PROVIDERS]
    SHARED["unchanged"](args.candidate, args.revision, args.commit, fixed + providers)
    for name in PROVIDERS:
        source = f"lean/Proofs/{name}.lean"
        if (args.trusted / source).exists():
            pinned = SHARED["git"](args.trusted, "rev-parse", f"{args.revision}:{source}")
            submitted = SHARED["git"](args.candidate, "rev-parse", f"{args.commit}:{source}")
            if pinned != submitted:
                raise SystemExit(f"{source}: differing inert source in reviewed tree")
    if (args.trusted / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.29.1":
        raise SystemExit("unexpected toolchain registration")


def check(args, root):
    validate(args)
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
            *mounts, image, "env", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin",
        ]

    # Lean resolves module prefixes through the first matching project directory.
    # Populate that directory with the reviewed prerequisites before the overlay.
    for area in ("Reference", "Models", "Requirements", "Proofs"):
        source = project_artifacts / area
        if source.is_dir():
            shutil.copytree(source, modules / area, ignore=shutil.ignore_patterns("Copy*"))
        else:
            (modules / area).mkdir(parents=True, exist_ok=True)
    module_path = f"{modules}:{baseline_path}"
    compiler = sandbox(module_path, "rw") + [str(lean), "--tstack=400000", "-DwarningAsError=true"]

    source_root = args.trusted / "lean"

    def compile_reviewed(module):
        run(compiler + [f"--root={source_root}", "-o", str(modules / f"{module}.olean"),
                        str(source_root / f"{module}.lean")])

    for module in EXPECTED_MODULES:
        compile_reviewed(module)
    expected_roots = [module.replace("/", ".") for module in EXPECTED_MODULES]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for name in PROVIDERS:
        paths = [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]
        if any(list((path / "Proofs").glob(f"{name}.olean*")) for path in paths):
            raise SystemExit(f"unexpected candidate provider artifact in expected overlay: {name}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    run(reviewed + ["--run", str(import_audit), *expected_roots])
    exported = output(reviewed + ["--run", str(export_source)])
    args.export.write_text(json.dumps(json.loads(exported), sort_keys=True) + "\n")
    for filename in PROVIDERS:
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
    for isa in ARCHITECTURES:
        filename = f"Copy{isa}Equal"
        prefix = f"Libp2p.Copy.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="copy-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
