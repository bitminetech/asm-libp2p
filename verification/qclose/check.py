#!/usr/bin/env python3
"""Check the QUIC CLOSE writer equal theorems against an independently pinned closure."""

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

HERE = Path("verification/qclose")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
LEAF_PROVIDERS = (
    "QEventARM64Steps", "QEventARM64", "QEventARM64Concurrency", "QEventARM64Equal",
    "QEventX86_64Steps", "QEventX86_64", "QEventX86_64Concurrency", "QEventX86_64Equal",
    *(f"QEventRISCV64{suffix}" for suffix in (
        "Decode", "Fetch", "Boundary", "Steps", "Interleavings", "Support", "", "Equal"
    )),
)
PROVIDERS = (
    *(f"QCloseARM64{part}" for part in (
        "Call", "Setup", "Return", "Serial", "Concurrency", "Properties", "Equal"
    )),
    *(f"QCloseX86_64{part}" for part in (
        "Steps", "Setup", "Call", "Memory", "ReturnSteps", "Return", "Locality", "Schedule",
        "Properties", "Access", "Effects", "Equal"
    )),
    *(f"QCloseRISCV64{part}" for part in (
        "Decode", "Fetch", "Boundary", "Locality", "Setup", "Memory", "Call", "Return",
        "Execution", "Properties", "Equal"
    )),
)
EXPECTED_MODULES = (
    "Reference/ShellRoom",
    "Reference/QRoom",
    "Reference/QEvent",
    "Reference/QClose",
    *(f"Models/QEvent{isa}" for isa in ARCHITECTURES),
    *(f"Requirements/QEvent{isa}" for isa in ARCHITECTURES),
    "Models/QEventRISCV64Schedule",
    *(f"Requirements/QEvent{isa}Equal" for isa in ARCHITECTURES),
    *(f"Models/QClose{isa}" for isa in ARCHITECTURES),
    *(f"Requirements/QClose{isa}" for isa in ARCHITECTURES),
    *(f"Requirements/QClose{isa}Equal" for isa in ARCHITECTURES),
)
BASELINE = (
    "+Models.StreamHandleRISCV64", "+Proofs.MplexHeaderARM64", "+Proofs.MplexHeaderX86_64Concurrency",
    "+Proofs.MplexHeaderRISCV64", "+Proofs.MplexHeaderRISCV64Frame",
    "+Proofs.HandleRISCV64Boundary", "+Proofs.PeerX86_64Gate",
    "+Proofs.HandleARM64Steps", "+Proofs.ShellAddressARM64Steps",
    "Proofs.ShellAddressRISCV64Operands",
    "Proofs.ShellAddressX86_64Steps", "Models.RISCV64Placement", "Models.VarintLengthARM64",
    "Models.VarintLengthX86_64Trace", "Models.YamuxHeaderX86_64Trace", "Models.WakeAtRISCV64",
    "Proofs.Baseline", "Proofs.RISCV64LinuxRAM",
    "Proofs.ShellSizeARM64Steps", "Proofs.ShellSizeX86_64Steps",
    "Proofs.ShellSizeRISCV64Steps", "Proofs.ShellRoomRISCV64Steps",
    "Proofs.ShellPollSetRISCV64Boundary", "Proofs.ShellPollSetRISCV64RAM",
    "Proofs.WakeAtRISCV64RAM", "Proofs.VarintLengthRISCV64Output",
    *(f"Proofs.VarintLength{isa}Concurrency" for isa in ARCHITECTURES),
    "Proofs.VarintLengthRISCV64Fetch", "Proofs.VarintPutRISCV64RAM",
    *(f"Equal.VarintPut{isa}" for isa in ARCHITECTURES), "+X86.Effects", "+X86.Theorems",
)
PRIOR_REVIEWED = "346017db775a76df45a7ed0f7fcffd3279325c04"
PRIOR_VERIFIED = "0e41b6307b2929f0a4291220150924105ef41840"
QEVENT_VERIFIED = "ac4f1a01bd6d7a57e5721eabd51b089ed23d0199"
FORBIDDEN = ("QClose", "QEvent", "Hash", "IdLess", "McSent", "QStreamOf", "QConnOf", "PartialFlags", "QStreamBind", "QConnBind", "QReason", "SeenDelivered", "CheckAddr", "McTail", "SeenTail", "PeerConns", "McArgs", "SeenArgs", "BackoffSecs", "QRoom", "ListScore", "ListOutbound", "PeerOther")
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  let forbidden := ["Proofs.QClose", "Proofs.QEvent", "Proofs.Hash", "Proofs.IdLess", "Proofs.McSent", "Proofs.QStreamOf", "Proofs.QConnOf", "Proofs.PartialFlags", "Proofs.QStreamBind", "Proofs.QConnBind", "Proofs.QReason", "Proofs.SeenDelivered", "Proofs.CheckAddr", "Proofs.McTail", "Proofs.SeenTail", "Proofs.PeerConns", "Proofs.McArgs", "Proofs.SeenArgs", "Proofs.BackoffSecs", "Proofs.QRoom",
    "Proofs.ListScore", "Proofs.ListOutbound", "Proofs.PeerOther"]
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
    leaf_sources = [f"lean/Proofs/{name}.lean" for name in LEAF_PROVIDERS]
    run(["git", "-C", str(args.candidate), "diff", "--exit-code",
         QEVENT_VERIFIED, args.commit, "--", *leaf_sources])
    earlier = git(args.candidate, "diff", "--name-only", "--diff-filter=A",
                  PRIOR_REVIEWED, PRIOR_VERIFIED, "--", "lean/Proofs").splitlines()
    if len(earlier) != 393:
        raise SystemExit("unexpected prior verified provider set")
    if git(args.trusted, "ls-tree", args.revision, *earlier):
        raise SystemExit("earlier candidate providers exist in the reviewed checkout")
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", PRIOR_VERIFIED, args.commit, "--", *earlier])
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
    run(reviewed + ["--run", str(import_audit), *expected_roots])
    exported = output(reviewed + ["--run", str(export_source)])
    args.export.write_text(json.dumps(json.loads(exported), sort_keys=True) + "\n")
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
    for function in ("QEvent", "QClose"):
        for isa in ARCHITECTURES:
            filename = f"{function}{isa}Equal"
            prefix = f"Libp2p.{function}.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="qclose-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
