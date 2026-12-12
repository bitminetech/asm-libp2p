#!/usr/bin/env python3
"""Check an isolated PartialFlags provider against the pinned GossipSub partial-message capability and execution models."""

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

HERE = Path("verification/partial-flags")
AUDIT = Path("tests/verification/lean")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/verification/check-yamux-pinned.py"))
BASE_EXPECTED = "a0cf323dcbc75f901cb86a9b08b2e9f6fb298efa"
BASE_CANDIDATE = "f3180b1cb7be320cd356d7e0695a59c726b021f0"
PROVIDERS = (
    "ARM64Steps", "ARM64Path", "ARM64Schedule", "ARM64Equal",
    "X86_64Steps", "X86_64Slice", "X86_64Path", "X86_64Call", "X86_64Locality",
    "X86_64Schedule", "X86_64Equal",
    "RISCV64Decode", "RISCV64Fetch", "RISCV64Boundary", "RISCV64Locality",
    "RISCV64Path", "RISCV64Return", "RISCV64Setup", "RISCV64Interleavings",
    "RISCV64Execution", "RISCV64Equal",
)
# Recompile the independently checked earlier lemmas used by this provider from
# the immutable candidate base. The expected import graph has none of them.
PREREQUISITES = ("SeenDeliveredARM64Steps", "SeenDeliveredX86_64Steps", "SeenDeliveredRISCV64Shared")
PROVIDER_PATHS = tuple(f"lean/Proofs/PartialFlags{suffix}.lean" for suffix in PROVIDERS)
ISAS = ("ARM64", "X86_64", "RISCV64")
IMPORTS = """import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Requirements.PartialFlags}] {} (loadExts := false)
  let forbidden := ["Proofs.PartialFlags", "Proofs.QReason", "Proofs.SeenDelivered", "Proofs.CheckAddr", "Proofs.PeerConns", "Proofs.ActionShrink", "Proofs.McArgs", "Proofs.SeenArgs", "Proofs.QRoom", "Proofs.BackoffSecs", "Proofs.ListOutbound", "Proofs.PeerOther", "Proofs.ListScore"]
  for module in env.header.moduleNames do
    if forbidden.any (fun provider => module.toString.startsWith provider) then
      throw (IO.userError s!"candidate provider in expected requirements: {module}")
  IO.println s!"EXPECTED IMPORTS PASS {env.header.moduleNames.size} reviewed modules"
"""


def output(command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def run(command, **kwargs):
    subprocess.run(command, check=True, **kwargs)


def validate(args):
    git = SHARED["git"]
    for repo, revision in ((args.candidate, args.commit), (args.trusted, args.revision)):
        SHARED["check_revision"](repo, revision)
        if git(repo, "status", "--porcelain", "--untracked-files=all"):
            raise SystemExit(f"{repo}: expected clean checkout")
    if args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
        raise SystemExit("the expected checkout must be separate")
    if Path(__file__).resolve() != args.trusted / HERE / "check.py":
        raise SystemExit("run this verifier from the reviewed checkout")
    if git(args.trusted, "ls-tree", args.revision, *PROVIDER_PATHS,
           *(f"lean/Proofs/{name}.lean" for name in PREREQUISITES)):
        raise SystemExit("candidate provider exists in the reviewed tree")
    prior = git(args.candidate, "diff", "--name-only", "--diff-filter=A", BASE_EXPECTED,
                BASE_CANDIDATE, "--", "lean/Proofs").splitlines()
    if len(prior) != 246:
        raise SystemExit("unexpected earlier provider set")
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", BASE_CANDIDATE,
         args.commit, "--", *prior])
    excludes = [f":(exclude){p}" for p in [*PROVIDER_PATHS, *prior]]
    excludes += SHARED["later_provider_exclusions"](args.candidate, args.revision, args.commit)
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", args.revision,
         args.commit, "--", ".", *excludes])


def check(args, root):
    validate(args)
    lean = Path(shutil.which("lean")).resolve()
    if ((args.trusted / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.29.1" or
            not output([str(lean), "--version"]).startswith("Lean (version 4.29.1,")):
        raise SystemExit("unexpected Lean toolchain")
    run(["lake", "build", "Requirements.PartialFlags", "X86.Effects", "X86.Theorems",
         "Proofs.ShellSizeARM64Steps", "Proofs.ShellSizeX86_64Steps",
         "Proofs.ShellAddressX86_64Steps", "Proofs.VarintLengthARM64Concurrency",
         "Proofs.VarintLengthX86_64Concurrency", "Proofs.VarintPutX86_64Concurrency",
         "Proofs.RISCV64LinuxRAM", "Proofs.ShellPollEventsRISCV64RAM",
         "Proofs.ShellSizeRISCV64RAM", "Proofs.ShellSizeRISCV64Steps",
         "Proofs.ShellAddressRISCV64Control", "Proofs.TopicTidyRISCV64Steps",
         "Proofs.VarintLengthRISCV64Fetch", "Proofs.ParamsX86_64Steps",
         "Proofs.ShellAddressRISCV64Operands", "Models.SeenDeliveredX86_64"], cwd=args.trusted)
    trusted_path = output(["lake", "env", "printenv", "LEAN_PATH"], cwd=args.trusted)
    for folder in trusted_path.split(os.pathsep):
        proofs = Path(folder) / "Proofs"
        if list(proofs.glob("PartialFlags*.olean")) or any(
                (proofs / f"{name}.olean").exists() for name in PREREQUISITES):
            raise SystemExit("candidate artifact exists in expected search path")
    image = output(args.docker + ["build", "--quiet", str(args.trusted / "platform/linux")]).splitlines()[-1]
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", image):
        raise SystemExit("invalid verifier container identity")

    source = root / "source"
    (source / "Proofs").mkdir(parents=True)
    for item in PROVIDER_PATHS:
        provider = source / Path(item).relative_to("lean")
        provider.write_bytes(subprocess.check_output(
            ["git", "-C", str(args.candidate), "show", f"{args.commit}:{item}"]))
    for name in PREREQUISITES:
        path = f"Proofs/{name}.lean"
        (source / path).write_bytes(subprocess.check_output(
            ["git", "-C", str(args.candidate), "show", f"{BASE_CANDIDATE}:lean/{path}"]))
    expected_imports = source / "CheckExpectedImports.lean"
    expected_imports.write_text(IMPORTS)
    overlay = root / "overlay"
    proof_dir = overlay / "Proofs"
    trusted_proofs = args.trusted / ".lake/build/lib/lean/Proofs"
    shutil.copytree(trusted_proofs, proof_dir)
    emitted = root / "emitted"
    emitted.mkdir()

    def sandbox(path, writable=False):
        command = args.docker + [
            "run", "--rm", "--network", "none", "--read-only", "--tmpfs", "/tmp:mode=1777",
            "--user", f"{os.getuid()}:{os.getgid()}", "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges", "-w", str(root),
            "-v", f"{root}:{root}:ro", "-v", f"{args.trusted}:{args.trusted}:ro",
            "-v", f"{lean.parent.parent}:{lean.parent.parent}:ro",
        ]
        if writable:
            command += ["-v", f"{emitted}:{emitted}:rw"]
        return command + [image, "env", f"LEAN_PATH={path}", f"PATH={lean.parent}:/usr/bin:/bin",
                          str(lean), "--tstack=400000"]

    expected = sandbox(trusted_path)
    run(expected + ["--run", str(expected_imports)])
    model = output(expected + ["--run", str(args.trusted / HERE / "ExportImage.lean")])
    args.export.write_text(json.dumps(json.loads(model), sort_keys=True) + "\n")

    audited_path = f"{overlay}:{trusted_path}"
    for name in (*PREREQUISITES, *(f"PartialFlags{suffix}" for suffix in PROVIDERS)):
        artifact = emitted / f"{name}.olean"
        provider = source / "Proofs" / f"{name}.lean"
        run(sandbox(audited_path, writable=True) + ["-DwarningAsError=true", f"--root={source}",
                                                   "-o", str(artifact), str(provider)])
        if set(emitted.iterdir()) != {artifact} or not stat.S_ISREG(artifact.lstat().st_mode):
            raise SystemExit("unexpected proof artifact")
        shutil.copyfile(artifact, proof_dir / artifact.name)
        artifact.unlink()
    audited = sandbox(audited_path)
    for isa in ISAS:
        prefix = f"Libp2p.PartialFlags.{isa}"
        proof_module = f"Proofs.PartialFlags{isa}Equal"
        expected_module = f"Requirements.PartialFlags{isa}Equal"
        checked = output(audited + ["--run", str(args.trusted / AUDIT / "CheckARM64Equal.lean"),
                                   proof_module, expected_module, f"{prefix}.equal",
                                   f"{prefix}.requirements", "Libp2p.PartialFlags.subscription_mask"])
        print(next(line for line in checked.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
        run(audited + ["--run", str(args.trusted / AUDIT / "ReplayPreliminary.lean"),
                       proof_module, f"{prefix}.equal"])
    print(f"candidate {args.commit}\nexpected {args.revision}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--trusted", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--export", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--docker", nargs="+", default=["docker"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="partial-flags-") as root:
        check(args, Path(root))


if __name__ == "__main__":
    main()
