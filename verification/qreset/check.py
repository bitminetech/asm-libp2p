#!/usr/bin/env python3
"""Check the QUIC STREAM_RESET record equal theorems against an independently pinned closure."""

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

HERE = Path("verification/qreset")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = (
    *(f"QResetARM64{part}" for part in (
        "Call", "Setup", "Return", "Serial", "Concurrency", "Properties", "Equal",
    )),
    *(f"QResetX86_64{part}" for part in (
        "Steps", "Setup", "Call", "ReturnMemory", "Return", "Serial", "Locality",
        "Schedule", "Properties", "Equal",
    )),
    *(f"QResetRISCV64{part}" for part in (
        "Decode", "Fetch", "Boundary", "Locality", "Setup", "Prefix", "Call", "Reserve",
        "Invoke", "ReturnMemory", "Branch", "Finish", "Serial", "Schedule", "Properties", "Equal",
    )),
)
EXPECTED_MODULES = (
    "Reference/ShellRoom", "Reference/QRoom", "Reference/QEvent", "Reference/QReset",
    *(f"Models/QEvent{isa}" for isa in ARCHITECTURES),
    *(f"Requirements/QEvent{isa}" for isa in ARCHITECTURES),
    "Models/QEventRISCV64Schedule",
    *(f"Requirements/QEvent{isa}Equal" for isa in ARCHITECTURES),
    *(f"Models/QReset{isa}" for isa in ARCHITECTURES),
    *(f"Requirements/QReset{isa}" for isa in ARCHITECTURES),
    *(f"Requirements/QReset{isa}Equal" for isa in ARCHITECTURES),
)
UPSTREAM_ROOTS = (
    "Proofs.QEventARM64Equal", "Proofs.QEventX86_64Equal", "Proofs.QEventRISCV64Equal",
    "Proofs.ConnHandleRISCV64Registers", "Proofs.ShellAddressARM64Steps",
    "Proofs.HandleARM64Steps", "Proofs.MplexHeaderARM64", "Proofs.MplexHeaderX86_64",
    "Proofs.MplexHeaderRISCV64",
)
BASELINE = (
    "Proofs.ShellAddressRISCV64Operands",
    "Proofs.ShellAddressX86_64Steps", "Models.RISCV64Placement", "Models.VarintLengthARM64",
    "Models.VarintLengthX86_64Trace", "Models.YamuxHeaderX86_64Trace", "Models.WakeAtRISCV64",
    "Proofs.Baseline", "Proofs.RISCV64LinuxRAM",
    "Proofs.ShellSizeARM64Steps", "Proofs.ShellSizeX86_64Steps",
    "Proofs.ShellSizeRISCV64Steps", "Proofs.ShellRoomRISCV64Steps",
    "Proofs.ShellPollSetRISCV64Boundary", "Proofs.ShellPollSetRISCV64RAM",
    "Proofs.WakeAtRISCV64RAM", "Proofs.VarintLengthRISCV64Output",
    *(f"Proofs.VarintLength{isa}Concurrency" for isa in ARCHITECTURES),
    "Proofs.MplexHeaderRISCV64Frame", "Proofs.MplexHeaderX86_64Concurrency",
    "Equal.VarintPutARM64", "Equal.VarintPutX86_64", "Equal.VarintPutRISCV64",
    "Proofs.VarintLengthRISCV64Fetch", "Proofs.VarintPutRISCV64RAM", "+X86.Effects", "+X86.Theorems",
)
PRIOR_REVIEWED = "14a35b95e18c5d06fd6c345429104b37bb6111bd"
PRIOR_VERIFIED = "ac4f1a01bd6d7a57e5721eabd51b089ed23d0199"
FORBIDDEN = ("QReset", "QClose", "Hash", "QEvent", "IdLess", "McSent", "QStreamOf", "QConnOf", "PartialFlags", "QStreamBind", "QConnBind", "QReason", "SeenDelivered", "CheckAddr", "McTail", "SeenTail", "PeerConns", "McArgs", "SeenArgs", "BackoffSecs", "QRoom", "ListScore", "ListOutbound", "PeerOther")
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  let forbidden := ["Proofs.QReset", "Proofs.QClose", "Proofs.Hash", "Proofs.QEvent", "Proofs.IdLess", "Proofs.McSent", "Proofs.QStreamOf", "Proofs.QConnOf", "Proofs.PartialFlags", "Proofs.QStreamBind", "Proofs.QConnBind", "Proofs.QReason", "Proofs.SeenDelivered", "Proofs.CheckAddr", "Proofs.McTail", "Proofs.SeenTail", "Proofs.PeerConns", "Proofs.McArgs", "Proofs.SeenArgs", "Proofs.BackoffSecs", "Proofs.QRoom",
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
    earlier = git(args.candidate, "diff", "--name-only", "--diff-filter=A",
                  PRIOR_REVIEWED, PRIOR_VERIFIED, "--", "lean/Proofs").splitlines()
    if len(earlier) != 378:
        raise SystemExit("unexpected prior verified provider set")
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
    # Independently export the new models before any implementation providers
    # are introduced. Replay the exact prior QEvent/ConnHandle prerequisites
    # from the immutable, separately verified cumulative candidate.
    def compile_upstream(module):
        area, stem = module.split(".", 1)
        relative = f"{area}/{stem}"
        if (modules / f"{relative}.olean").is_file():
            return
        if area not in {"Reference", "Models", "Requirements", "Proofs"} or stem.startswith("QReset"):
            raise SystemExit(f"unexpected upstream module {module}")
        path = f"lean/{relative}.lean"
        content = subprocess.check_output(["git", "-C", str(args.candidate), "show",
                                           f"{PRIOR_VERIFIED}:{path}"])
        destination = staged_source / f"{relative}.lean"
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(content)
        for dependency in re.findall(rb"^import (.+)$", content, flags=re.MULTILINE):
            for imported in dependency.decode().split():
                if imported.split(".")[0] in {"Reference", "Models", "Requirements", "Proofs"}:
                    compile_upstream(imported)
        run(compiler + [f"--root={staged_source}", "-o", str(modules / f"{relative}.olean"),
                        str(destination)])

    for root_module in UPSTREAM_ROOTS:
        compile_upstream(root_module)
    for isa in ARCHITECTURES:
        run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                        f"Proofs.QEvent{isa}Equal", f"Libp2p.QEvent.{isa}.equal"])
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
        filename = f"QReset{isa}Equal"
        prefix = f"Libp2p.QReset.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        check = output(reviewed + [
            "--run", str(args.trusted / HERE / "CheckEqual.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements",
            "-" if isa == "ARM64" else f"{prefix}.Placement",
        ])
        print(next(line for line in check.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
        run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                        proof_module, theorem])
    for lemma in ("reservation_layout", "reservation_fits", "stream_fits", "reservation_last"):
        run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                        "Reference.QReset", f"Libp2p.QReset.{lemma}"])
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
    with tempfile.TemporaryDirectory(prefix="qreset-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
