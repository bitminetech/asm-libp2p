#!/usr/bin/env python3
"""Check the peer lookup equal theorems against an independently pinned closure."""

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

HERE = Path("verification/peer")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = (
    "PeerReference",
    *(f"PeerARM64{scope}" for scope in (
        "Prefix", "Setup", "Call", "Gate", "Select", "Return", "Concurrency", "Properties", "Equal"
    )),
    *(f"PeerX86_64{scope}" for scope in (
        "Steps", "Memory", "Setup", "Call", "Gate", "Select", "Execution", "Locality", "Schedule", "Properties", "Effects", "Equal"
    )),
    *(f"PeerRISCV64{scope}" for scope in (
        "Decode", "Fetch", "Registers", "Boundary", "Memory", "Locality", "Setup", "Call",
        "Execution", "Gate", "Select", "Return", "Schedule", "Equal"
    )),
)
EXPECTED_MODULES = (
    "Reference/Peer",
    "Models/PeerARM64",
    "Models/PeerX86_64",
    "Models/PeerRISCV64",
    "Requirements/PeerARM64",
    "Requirements/PeerARM64Equal",
    "Requirements/PeerX86_64",
    "Requirements/PeerX86_64Equal",
    "Requirements/PeerRISCV64",
    "Requirements/PeerRISCV64Equal",
)
BASELINE = (
    "Models.HandleRISCV64",
    "Models.HandleRISCV64Schedule",
    "Models.MplexHeaderARM64",
    "Models.MplexHeaderRISCV64",
    "Models.MplexHeaderX86_64",
    "Models.SlotARM64",
    "Models.SlotRISCV64",
    "Models.SlotX86_64",
    "Proofs.Baseline",
    "Proofs.MplexHeader",
    "Proofs.MplexHeaderRISCV64Frame",
    "Reference.Slot",
    "Requirements.SlotARM64Equal",
    "Requirements.SlotRISCV64",
    "Requirements.SlotRISCV64Equal",
    "Requirements.SlotX86_64Equal",
    "Proofs.ConnHandleARM64Steps",
    "Proofs.ConnHandleRISCV64Registers",
    "Proofs.ConnHandleReference",
    "Proofs.ConnHandleX86_64Steps",
    "Proofs.CopyX86_64Shadow",
    "Proofs.HandleARM64Equal",
    "Proofs.HandleRISCV64Boundary",
    "Proofs.HandleRISCV64Interleavings",
    "Proofs.HandleRISCV64Steps",
    "Proofs.MplexHeaderARM64",
    "Proofs.MplexHeaderRISCV64",
    "Proofs.MplexHeaderX86_64Concurrency",
    "Proofs.RISCV64LinuxRAM",
    "Proofs.ShellAddressX86_64Steps",
    "Proofs.ShellPollSetRISCV64RAM",
    "Proofs.ShellSizeRISCV64Steps",
    "Proofs.SlotARM64Concurrency",
    "Proofs.SlotARM64Equal",
    "Proofs.SlotRISCV64",
    "Proofs.SlotRISCV64Equal",
    "Proofs.SlotRISCV64Interleavings",
    "Proofs.SlotReference",
    "Proofs.SlotX86_64Concurrency",
    "Proofs.SlotX86_64Equal",
    "Proofs.VarintGetRISCV64Steps",
    "Proofs.VarintLengthRISCV64Fetch",
    "Proofs.WakeAtRISCV64RAM",
)
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  for module in env.header.moduleNames do
    if ["Proofs.PeerReference", "Proofs.PeerARM64", "Proofs.PeerX86_64", "Proofs.PeerRISCV64"].any
        (fun stem => module.toString.startsWith stem) then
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
             "verification", "docs/models/peer.md", "docs/reference/node.md",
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
            shutil.copytree(source, modules / area, ignore=shutil.ignore_patterns(*(f"{name}.*" for name in PROVIDERS)))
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
        filename = f"Peer{isa}Equal"
        prefix = f"Libp2p.Peer.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        refinement = "closed_refinement" if isa == "RISCV64" else "refinement"
        scheduler = "ClosedExecution.schedule" if isa == "RISCV64" else "Retires.schedule"
        check = output(reviewed + [
            "--run", str(args.trusted / "verification/mplex-header/CheckPlacement.lean"),
            proof_module, expected_module, theorem, f"{prefix}.PlacementClaim",
            f"Libp2p.Slot.{isa}.equal", f"Libp2p.Slot.{isa}.{refinement}", f"{prefix}.{scheduler}",
        ])
        print(next(line for line in check.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
        run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                        proof_module, theorem])
    for target, serial, schedule, scheduler in (
        ("ARM64", "Return", "Concurrency", "Retires.schedule"),
        ("X86_64", "Execution", "Schedule", "Retires.schedule"),
        ("RISCV64", "Return", "Schedule", "ClosedExecution.schedule"),
    ):
        for lemma, scope in (("serial", serial), (scheduler, schedule)):
            run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                            f"Proofs.Peer{target}{scope}", f"Libp2p.Peer.{target}.{lemma}"])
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
    with tempfile.TemporaryDirectory(prefix="peer-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
