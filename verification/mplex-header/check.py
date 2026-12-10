#!/usr/bin/env python3
"""Check the three Mplex candidates against a separate immutable expected closure."""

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

HERE = Path("verification/mplex-header")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
MIRRORED_PROOFS = tuple(f"MplexHeader{isa}Equal" for isa in ARCHITECTURES)
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  let forbidden := ["Proofs.MplexHeaderARM64Equal", "Proofs.MplexHeaderX86_64Equal",
    "Proofs.MplexHeaderRISCV64Equal"].map String.toName
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  for provider in forbidden do
    if (env.getModuleIdx? provider).isSome then
      throw (IO.userError s!"unexpected candidate proof in reviewed closure: {provider}")
  IO.println s!"EXPECTED IMPORTS PASS {env.header.moduleNames.size} reviewed modules"
"""
MODULES = {
    "ARM64": ("ARM64", "ARM64Concurrency"),
    "X86_64": ("X86_64", "X86_64Concurrency"),
    "RISCV64": ("RISCV64", "RISCV64Fetch", "RISCV64Boundary", "RISCV64Frame",
                "RISCV64Concurrency", "RISCV64Execution"),
}
CALLEES = {
    "ARM64": ("Libp2p.VarintPut.ARM64.equal",),
    "X86_64": ("Libp2p.VarintPut.X86_64.equal",),
    "RISCV64": ("Libp2p.VarintPut.RISCV64.equal", "Libp2p.VarintPut.RISCV64.actual_execution_reference_closed"),
}
BASELINE = [
    *(f"Equal.VarintPut{isa}" for isa in ARCHITECTURES),
    "Proofs.VarintLengthARM64Concurrency", "Proofs.VarintLengthRISCV64RAM",
    "Proofs.VarintLengthRISCV64Fetch", "Proofs.VarintPutRISCV64Output",
    "Proofs.VarintPutRISCV64Concurrency", "Proofs.VarintPutRISCV64Schedule",
    "+X86.Effects",
]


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
    if Path(__file__).resolve() != args.trusted / HERE / "check.py":
        raise SystemExit("run this verifier from the pinned expected checkout")
    fixed = [".gitmodules", "lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
             "platform", "tests/runner", "tests/verification", "tests/verify",
             "verification", "docs/models/mplex-header.md", "docs/reference/muxers.md",
             ".github/workflows"]
    # Existing verifiers compare every file under lean/. The expected sibling
    # mirrors the providers verbatim for that guard. Trusted compilation below
    # excludes them; only this independently pinned verifier differs.
    SHARED["unchanged"](args.candidate, args.revision, args.commit,
                        fixed + [f":(exclude){HERE / 'check.py'}"])
    for name in MIRRORED_PROOFS:
        source = f"lean/Proofs/{name}.lean"
        pinned = SHARED["git"](args.trusted, "rev-parse", f"{args.revision}:{source}")
        submitted = SHARED["git"](args.candidate, "rev-parse", f"{args.commit}:{source}")
        if pinned != submitted:
            raise SystemExit(f"{source}: expected compatibility mirror to be byte-identical")
        print(f"MIRROR {source} {pinned}", flush=True)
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

    run(sandbox(baseline_path, "rw") + [
        "python3", "-I", str(args.trusted / HERE / "build-reference.py"),
        "--lean", str(lean), "--output", str(modules), "--baseline", str(project_artifacts),
    ])
    print("ETHLIB PASS 1db5572e8a2fe0b0404741f619511cb9f2a496ef", flush=True)
    module_path = f"{modules}:{baseline_path}"
    compiler = sandbox(module_path, "rw") + [str(lean), "--tstack=400000", "-DwarningAsError=true"]

    source_root = args.trusted / "lean"

    def compile_reviewed(module):
        run(compiler + [f"--root={source_root}", "-o", str(modules / f"{module}.olean"),
                        str(source_root / f"{module}.lean")])

    compile_reviewed("Proofs/MplexHeader")
    expected_roots = ["Proofs.MplexHeader", "Reference.MplexHeader"]
    for isa in ARCHITECTURES:
        trusted_modules = [f"Proofs/MplexHeader{module}" for module in MODULES[isa]]
        trusted_modules += [f"Requirements/MplexHeader{isa}Equal"]
        for module in (f"Models/MplexHeader{isa}", *trusted_modules):
            compile_reviewed(module)
            expected_roots.append(module.replace("/", "."))
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for name in MIRRORED_PROOFS:
        if any((modules / "Proofs").glob(f"{name}.olean*")):
            raise SystemExit(f"unexpected candidate provider artifact in expected overlay: {name}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    run(reviewed + ["--run", str(import_audit), *expected_roots])
    exported = output(reviewed + ["--run", str(export_source)])
    args.export.write_text(json.dumps(json.loads(exported), sort_keys=True) + "\n")
    for isa in ARCHITECTURES:
        filename = f"MplexHeader{isa}Equal"
        candidate = staged_source / "Proofs" / f"{filename}.lean"
        candidate.parent.mkdir(parents=True, exist_ok=True)
        path = f"lean/Proofs/{filename}.lean"
        candidate.write_bytes(subprocess.check_output(["git", "-C", str(args.candidate), "show",
                                                      f"{args.commit}:{path}"]))
        # Keep reviewed imports read-only. Admit only the one resulting module
        # into the audit overlay and reject indirect output paths.
        emitted = root / f"emitted-{isa}"
        emitted.mkdir()
        artifact = emitted / f"{filename}.olean"
        run(sandbox(module_path, writable=emitted) + audit + [
            "-DwarningAsError=true", f"--root={staged_source}", "-o", str(artifact), str(candidate),
        ])
        if set(emitted.iterdir()) != {artifact} or not stat.S_ISREG(artifact.lstat().st_mode):
            raise SystemExit(f"unexpected candidate artifact from {isa}")
        shutil.copyfile(artifact, modules / "Proofs" / artifact.name)
        prefix = f"Libp2p.MplexHeader.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        check = output(reviewed + [
            "--run", str(args.trusted / CHECKS / "lean/CheckARM64Equal.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements", *CALLEES[isa],
            f"{prefix}.refinement", f"{prefix}.observed_steps", f"{prefix}.retires_schedule",
            "Libp2p.MplexHeader.wire_matches_mplex", "Libp2p.MplexHeader.caller_wire",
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
    with tempfile.TemporaryDirectory(prefix="mplex-header-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
