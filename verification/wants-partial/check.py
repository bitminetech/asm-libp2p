#!/usr/bin/env python3
"""Check the GossipSub WantsPartial equal theorems against an independently pinned closure."""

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

HERE = Path("verification/wants-partial")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
LEAF_PROVIDERS = (
    "SeenDeliveredARM64Steps",
    "PartialFlagsARM64Steps",
    "PartialFlagsARM64Path",
    "PartialFlagsARM64Schedule",
    "PartialFlagsARM64Equal",
    "SeenDeliveredX86_64Steps",
    "PartialFlagsX86_64Steps",
    "PartialFlagsX86_64Slice",
    "PartialFlagsX86_64Path",
    "PartialFlagsX86_64Call",
    "PartialFlagsX86_64Locality",
    "PartialFlagsX86_64Schedule",
    "PartialFlagsX86_64Equal",
    "PartialFlagsRISCV64Decode",
    "PartialFlagsRISCV64Fetch",
    "SeenDeliveredRISCV64Shared",
    "PartialFlagsRISCV64Boundary",
    "PartialFlagsRISCV64Interleavings",
    "PartialFlagsRISCV64Locality",
    "PartialFlagsRISCV64Path",
    "PartialFlagsRISCV64Return",
    "PartialFlagsRISCV64Setup",
    "PartialFlagsRISCV64Execution",
    "PartialFlagsRISCV64Equal",
    "SendsPartialARM64Calls",
    "SendsPartialARM64Prefix",
    "SendsPartialARM64Flags",
    "SendsPartialARM64Topic",
    "SendsPartialARM64Return",
    "SendsPartialARM64Serial",
    "SendsPartialARM64Properties",
    "SendsPartialARM64Concurrency",
    "SendsPartialARM64",
    "SendsPartialX86_64Calls",
    "QCloseX86_64Steps",
    "SendsPartialX86_64Prefix",
    "SendsPartialInput",
    "SendsPartialX86_64Flags",
    "SendsPartialX86_64Topic",
    "PeerOtherX86_64Steps",
    "McSentX86_64Steps",
    "SendsPartialX86_64SuffixSteps",
    "SendsPartialX86_64Return",
    "SendsPartialX86_64Serial",
    "SendsPartialX86_64Properties",
    "SendsPartialX86_64Preserved",
    "SendsPartialX86_64Locality",
    "SendsPartialX86_64Schedule",
    "SendsPartialX86_64",
    "SendsPartialRISCV64Decode",
    "QEventRISCV64Decode",
    "QEventRISCV64Fetch",
    "QEventRISCV64Steps",
    "SendsPartialRISCV64Fetch",
    "SendsPartialRISCV64Boundary",
    "QEventRISCV64Boundary",
    "QEventRISCV64Interleavings",
    "QEventRISCV64Support",
    "SendsPartialRISCV64Locality",
    "SendsPartialRISCV64Setup",
    "SendsPartialRISCV64Flags",
    "SendsPartialRISCV64Memory",
    "SendsPartialRISCV64Bridge",
    "SendsPartialRISCV64Topic",
    "SendsPartialRISCV64Return",
    "SendsPartialRISCV64Execution",
    "SendsPartialRISCV64Properties",
    "SendsPartialRISCV64",
)
PROVIDERS = (
    "WantsPartialARM64Calls",
    "WantsPartialARM64Prefix",
    "WantsPartialARM64Flags",
    "WantsPartialARM64Topic",
    "WantsPartialARM64Return",
    "WantsPartialARM64Serial",
    "WantsPartialARM64Properties",
    "WantsPartialARM64Concurrency",
    "WantsPartialARM64",
    "WantsPartialX86_64Calls",
    "WantsPartialX86_64Prefix",
    "WantsPartialX86_64Flags",
    "WantsPartialX86_64Topic",
    "WantsPartialX86_64SuffixSteps",
    "WantsPartialX86_64Return",
    "WantsPartialX86_64Serial",
    "WantsPartialX86_64Properties",
    "WantsPartialX86_64Preserved",
    "WantsPartialX86_64Locality",
    "WantsPartialX86_64Schedule",
    "WantsPartialX86_64",
    "WantsPartialRISCV64Decode",
    "WantsPartialRISCV64Fetch",
    "WantsPartialRISCV64Boundary",
    "WantsPartialRISCV64Locality",
    "WantsPartialRISCV64Setup",
    "WantsPartialRISCV64Flags",
    "WantsPartialRISCV64Memory",
    "WantsPartialRISCV64Bridge",
    "WantsPartialRISCV64Topic",
    "WantsPartialRISCV64Return",
    "WantsPartialRISCV64Execution",
    "WantsPartialRISCV64Properties",
    "WantsPartialRISCV64",
)
EXPECTED_MODULES = (
    "Reference/WantsPartial",
    "Models/SendsPartialARM64",
    "Requirements/SendsPartialARM64",
    "Requirements/SendsPartialARM64Equal",
    "Models/SendsPartialX86_64",
    "Requirements/SendsPartialX86_64",
    "Requirements/SendsPartialX86_64Equal",
    "Models/SendsPartialRISCV64",
    "Requirements/SendsPartialRISCV64",
    "Requirements/SendsPartialRISCV64Equal",
    "Models/WantsPartialARM64",
    "Requirements/WantsPartialARM64",
    "Requirements/WantsPartialARM64Equal",
    "Models/WantsPartialX86_64",
    "Requirements/WantsPartialX86_64",
    "Requirements/WantsPartialX86_64Equal",
    "Models/WantsPartialRISCV64",
    "Requirements/WantsPartialRISCV64",
    "Requirements/WantsPartialRISCV64Equal",
)
BASELINE = (
    "+Models.SeenDeliveredARM64",
    "+Models.SeenDeliveredX86_64",
    "+Models.SeenDeliveredRISCV64",
    "+Models.McSentX86_64",
    "+Models.PartialFlagsARM64",
    "+Models.PartialFlagsARM64Contract",
    "+Models.PartialFlagsRISCV64",
    "+Models.PartialFlagsRISCV64Contract",
    "+Models.PartialFlagsRISCV64Schedule",
    "+Models.PartialFlagsX86_64",
    "+Models.PartialFlagsX86_64Contract",
    "+Models.PeerOtherX86_64",
    "+Models.QEventRISCV64",
    "+Models.QEventRISCV64Schedule",
    "+Models.SeenDeliveredARM64Contract",
    "+Models.SeenDeliveredRISCV64",
    "+Models.SeenDeliveredX86_64",
    "+Models.StreamHandleRISCV64",
    "+Models.TopicAtARM64",
    "+Models.TopicAtX86_64",
    "+Models.VarintLengthX86_64Trace",
    "+Proofs.HandleARM64Steps",
    "+Proofs.HandleRISCV64Boundary",
    "+Proofs.MplexHeader",
    "+Proofs.MplexHeaderARM64",
    "+Proofs.MplexHeaderRISCV64",
    "+Proofs.MplexHeaderRISCV64Frame",
    "+Proofs.MplexHeaderX86_64",
    "+Proofs.MplexHeaderX86_64Concurrency",
    "+Proofs.ParamsX86_64Steps",
    "+Proofs.RISCV64LinuxRAM",
    "+Proofs.RoomRISCV64Steps",
    "+Proofs.ShellAddressRISCV64Control",
    "+Proofs.ShellAddressRISCV64Operands",
    "+Proofs.ShellAddressX86_64Steps",
    "+Proofs.ShellEntryX86_64",
    "+Proofs.ShellPollSetRISCV64Boundary",
    "+Proofs.ShellPollSetRISCV64RAM",
    "+Proofs.ShellRoomRISCV64Steps",
    "+Proofs.ShellSizeARM64Steps",
    "+Proofs.ShellSizeRISCV64RAM",
    "+Proofs.ShellSizeRISCV64Steps",
    "+Proofs.ShellSizeX86_64Steps",
    "+Proofs.TopicAtARM64Concurrency",
    "+Proofs.TopicAtARM64Equal",
    "+Proofs.TopicAtRISCV64",
    "+Proofs.TopicAtRISCV64Equal",
    "+Proofs.TopicAtX86_64Concurrency",
    "+Proofs.TopicAtX86_64Equal",
    "+Proofs.TopicTidyRISCV64Steps",
    "+Proofs.VarintLengthARM64Concurrency",
    "+Proofs.VarintLengthRISCV64Fetch",
    "+Proofs.VarintLengthRISCV64Output",
    "+Proofs.VarintLengthX86_64Concurrency",
    "+Proofs.VarintPutX86_64Concurrency",
    "+Proofs.WakeAtRISCV64RAM",
    "+Reference.PartialFlags",
    "+Reference.QEvent",
    "+Reference.SendsPartial",
    "+Reference.TopicAt",
    "+Requirements.PartialFlagsARM64Equal",
    "+Requirements.PartialFlagsRISCV64Equal",
    "+Requirements.PartialFlagsX86_64Equal",
    "+Requirements.QCloseX86_64",
    "+Requirements.QEventRISCV64",
    "+Requirements.TopicAtARM64Equal",
    "+Requirements.TopicAtRISCV64Equal",
    "+Requirements.TopicAtX86_64Equal",
    "+X86.Effects",
    "+X86.Theorems",
)
PRIOR_REVIEWED = "8f5a4c806fad1ea01cb0e293141ca0dbf7ff3cb6"
PRIOR_VERIFIED = "45ea263e3e3138801e6c75a275e3a27f0bd469eb"
FORBIDDEN = ("WantsPartial", "SendsPartial", "QReset", "QClose", "QEvent", "Hash", "IdLess", "McSent",
             "QStreamOf", "QConnOf", "PartialFlags", "QStreamBind", "QConnBind", "QReason",
             "SeenDelivered", "CheckAddr", "McTail", "SeenTail", "PeerConns", "McArgs",
             "SeenArgs", "BackoffSecs", "QRoom", "ListScore", "ListOutbound", "PeerOther")
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let forbidden := args.takeWhile (· != "--")
  let roots := (args.drop (forbidden.length + 1)).toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  for module in env.header.moduleNames do
    if forbidden.any (fun provider => module.toString.startsWith provider) then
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
    if git(args.trusted, "ls-tree", args.revision, *providers):
        raise SystemExit("candidate provider source exists in the reviewed checkout")
    earlier = git(args.candidate, "diff", "--name-only", "--diff-filter=A",
                  PRIOR_REVIEWED, PRIOR_VERIFIED, "--", "lean/Proofs").splitlines()
    if len(earlier) != 491:
        raise SystemExit("unexpected prior verified provider set")
    if git(args.trusted, "ls-tree", args.revision, *earlier):
        raise SystemExit("earlier candidate providers exist in the reviewed checkout")
    # Only the previously registered SendsPartial providers may use the new
    # exact call layout. The shared gate verifies their complete closed set.
    unchanged_prior = [path for path in earlier if not Path(path).name.startswith("SendsPartial")]
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", PRIOR_VERIFIED, args.commit, "--", *unchanged_prior])
    if any(f"lean/Proofs/{name}.lean" not in earlier for name in LEAF_PROVIDERS):
        raise SystemExit("nested provider must be anchored in the accepted earlier candidate")
    excluded = [f":(exclude){path}" for path in (*providers, *earlier)]
    excluded.extend(SHARED["later_provider_exclusions"](args.candidate, args.revision, args.commit))
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", args.revision,
         args.commit, "--", ".", *excluded])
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
            shutil.copytree(source, modules / area, ignore=shutil.ignore_patterns(*(f"{name}*" for name in FORBIDDEN)) if area == "Proofs" else None)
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
    for path in [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]:
        for name in FORBIDDEN:
            if list((path / "Proofs").glob(f"{name}*.olean*")):
                raise SystemExit(f"unexpected provider artifact in expected closure: {name}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    run(reviewed + ["--run", str(import_audit), *(f"Proofs.{name}" for name in FORBIDDEN), "--", *expected_roots])
    exported = output(reviewed + ["--run", str(export_source)])
    previous_export = args.trusted / "verification/sends-partial/ExportImage.lean"
    previous = output(reviewed + ["--run", str(previous_export)])
    args.export.write_text(json.dumps({"wants_partial": json.loads(exported),
                                      "sends_partial": json.loads(previous)}, sort_keys=True) + "\n")
    for filename in (*LEAF_PROVIDERS, *PROVIDERS):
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
    for function in ("TopicAt", "PartialFlags", "SendsPartial", "WantsPartial"):
        for isa in ARCHITECTURES:
            filename = f"{function}{isa}Equal"
            prefix = f"Libp2p.{function}.{isa}"
            theorem = f"{prefix}.equal"
            proof_module = f"Proofs.{function}{isa}" if function in ("SendsPartial", "WantsPartial") else f"Proofs.{filename}"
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
    with tempfile.TemporaryDirectory(prefix="wants-partial-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
