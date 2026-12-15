#!/usr/bin/env python3
"""Check the connection output Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/conn-out")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
NOISE_PIN = "24f2ccdaeb9fb79a4af73c794f856c17c84a16db"
PRIOR_EXPECTED = "8f368be9d2fedafb86bab10b37c339f2513ffbff"
PRIOR_CANDIDATE = "6ebb717a325197760481987ce2c3b62b5f32ca90"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxFindLayout",
     "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode", "MsPutRISCV64Decode",
     "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps", "NoiseOutARM64Steps",
     "NoiseOutRISCV64Decode", "NoiseOutRISCV64Interleavings", "NoiseOutX86_64Steps", "PeerEvictARM64Steps",
     "PeerEvictReference", "PeerEvictX86_64Steps", "PeerReleaseReference", "QEventRISCV64Decode",
     "QEventRISCV64Interleavings", "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings",
     "ShellLayoutReference",),
    ("IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds", "IdxFindRISCV64Fetch",
     "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments", "KeepOutboundRISCV64Fetch",
     "ListOutboundRISCV64Fetch", "MsPutRISCV64Fetch", "MsPutRISCV64Steps", "MsPutX86_64Locality",
     "MsPutX86_64Segments", "NoiseOutARM64Path", "NoiseOutRISCV64Fetch", "NoiseOutX86_64Concurrency",
     "NoiseOutX86_64Path", "PeerEvictARM64Segments", "PeerEvictX86_64Segments", "QEventRISCV64Fetch",
     "QStreamOfRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",),
    ("IdLessRISCV64Boundary", "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop",
     "IdxFindX86_64Schedule", "ListOutboundRISCV64Steps", "MsPutARM64Steps", "MsPutRISCV64RAM",
     "MsPutX86_64Loop", "MsPutX86_64Schedule", "NoiseOutARM64", "NoiseOutARM64Concurrency",
     "NoiseOutRISCV64Boundary", "NoiseOutX86_64", "PeerReleaseARM64Steps", "QEventRISCV64Boundary",
     "QEventRISCV64Steps", "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps",),
    ("IdLessRISCV64Support", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "MsPutARM64Frame",
     "MsPutARM64Schedule", "MsPutRISCV64Boundary", "MsPutX86_64Call", "NoiseOutARM64Equal",
     "NoiseOutRISCV64Support", "NoiseOutX86_64Equal", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QStreamOfRISCV64Support", "SeenFindTransport",),
    ("IdxFindRISCV64Locality", "IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary", "MsPutARM64Loop",
     "MsPutRISCV64Locality", "MsPutX86_64Equal", "NoiseOutRISCV64Scalar", "PeerReleaseARM64Loop",),
    ("IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "MsPutARM64Call",
     "MsPutRISCV64Path", "NoiseOutRISCV64", "PeerReleaseARM64Call",),
    ("IdxFindRISCV64Observations", "IdxFindRISCV64Scalar", "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps",
     "MsPutARM64Equal", "MsPutRISCV64Observations", "MsPutRISCV64Scalar", "NoiseOutRISCV64Equal",
     "PeerReleaseARM64Equal",),
    ("IdxFindRISCV64Ops", "KeepOutboundRISCV64Access", "MsPutRISCV64Branches", "MsPutRISCV64Ops",
     "PeerEvictARM64Memory", "PeerEvictX86_64Memory",),
    ("KeepOutboundRISCV64Memory", "MsPutRISCV64Store",),
    ("KeepOutboundRISCV64BranchOps", "MsPutRISCV64Return",),
    ("MsPutRISCV64Loop",),
    ("MsPutRISCV64Setup",),
    ("MsPutRISCV64Call",),
    ("MsPutRISCV64Equal",),
)
EXPECTED = (
    ("Models/IdxFindRISCV64", "Models/MsPutRISCV64", "Models/NoiseOutImage", "Models/PeerReleaseRISCV64",
     "Reference/Hash", "Reference/IdLess", "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs",
     "Reference/MsPut", "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs",
     "Reference/ShellLayout", "Requirements/NoiseOut",),
    ("Models/IdxAddARM64", "Models/MsPutARM64", "Models/MsPutRISCV64Contract", "Models/MsPutX86_64",
     "Models/NoiseOutARM64", "Models/NoiseOutRISCV64", "Models/NoiseOutX86_64", "Models/PeerReleaseARM64",
     "Models/PeerReleaseRISCV64Contract", "Models/PeerReleaseX86_64", "Reference/ConnOut",
     "Reference/IdxFind", "Reference/NoiseOut", "Reference/PeerEvict", "Reference/QStreamOf",
     "Requirements/IdLessRISCV64", "Requirements/KeepOutboundRISCV64",),
    ("Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract",
     "Models/IdxFindX86_64", "Models/MsPutARM64Contract", "Models/MsPutRISCV64Schedule",
     "Models/MsPutX86_64Contract", "Models/PeerReleaseARM64Contract", "Models/PeerReleaseX86_64Contract",
     "Reference/SeenFind", "Requirements/NoiseOutARM64", "Requirements/NoiseOutRISCV64",
     "Requirements/NoiseOutX86_64", "Requirements/QStreamOfRISCV64",),
    ("Models/ConnOutARM64", "Models/ConnOutRISCV64", "Models/ConnOutX86_64",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/NoiseOutRISCV64Schedule",
     "Models/PeerEvictARM64", "Models/PeerEvictX86_64", "Models/QStreamOfRISCV64Schedule",
     "Requirements/MsPutARM64Equal", "Requirements/MsPutRISCV64Equal", "Requirements/MsPutX86_64Equal",
     "Requirements/NoiseOutARM64Equal", "Requirements/NoiseOutX86_64Equal",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",),
    ("Models/ConnOutARM64Contract", "Models/ConnOutX86_64Contract", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Requirements/IdxFindX86_64Equal",
     "Requirements/NoiseOutRISCV64Equal",),
    ("Models/ConnOutRISCV64Contract", "Requirements/ConnOutARM64Equal", "Requirements/ConnOutX86_64Equal",),
    ("Requirements/ConnOutRISCV64Equal",),
)
SUBMISSION = (
    ("ConnOutARM64Steps", "ConnOutRISCV64Decode", "ConnOutRISCV64Unique", "ConnOutReference",
     "ConnOutX86_64Steps",),
    ("ConnOutARM64Segments", "ConnOutFrame", "ConnOutRISCV64Fetch", "ConnOutRISCV64Stage",
     "ConnOutX86_64Segments", "ConnOutX86_64Stage",),
    ("ConnOutARM64Stage", "ConnOutRISCV64Boundary", "ConnOutX86_64Memory",),
    ("ConnOutARM64Memory", "ConnOutRISCV64Memory", "ConnOutX86_64Setup",),
    ("ConnOutARM64Setup", "ConnOutRISCV64Ops", "ConnOutX86_64Ms",),
    ("ConnOutARM64Ms", "ConnOutARM64Unique", "ConnOutRISCV64Recorded", "ConnOutX86_64Noise",),
    ("ConnOutARM64Noise", "ConnOutRISCV64Branch", "ConnOutRISCV64Transfer", "ConnOutX86_64Writes",),
    ("ConnOutARM64Writes", "ConnOutRISCV64Setup", "ConnOutX86_64Prepare",),
    ("ConnOutARM64Prepare", "ConnOutRISCV64Delta", "ConnOutX86_64Loop", "ConnOutX86_64Restore",),
    ("ConnOutARM64Loop", "ConnOutARM64Restore", "ConnOutRISCV64Ms", "ConnOutX86_64Tail",),
    ("ConnOutARM64Tail", "ConnOutRISCV64Between", "ConnOutX86_64Safety",),
    ("ConnOutARM64Safety", "ConnOutRISCV64Noise", "ConnOutX86_64Equal",),
    ("ConnOutARM64Equal", "ConnOutRISCV64Writes",),
    ("ConnOutRISCV64Resume",),
    ("ConnOutRISCV64Prepare",),
    ("ConnOutRISCV64Byte",),
    ("ConnOutRISCV64Step",),
    ("ConnOutRISCV64Loop",),
    ("ConnOutRISCV64Finish",),
    ("ConnOutRISCV64Safety",),
    ("ConnOutRISCV64Trace",),
    ("ConnOutRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+X86.Effects", "+X86.Theorems",
    "Models.GsReadyRISCV64",
    "Models.IdLessRISCV64",
    "Models.KeepOutboundRISCV64",
    "Models.ListOutboundRISCV64",
    "Models.ListOutboundRISCV64Schedule",
    "Models.MuxRstRISCV64RAM",
    "Models.QEventRISCV64",
    "Models.QEventRISCV64Schedule",
    "Models.QStreamOfRISCV64",
    "Models.RISCV64Placement",
    "Models.ShellLayoutARM64",
    "Models.VarintLengthARM64",
    "Models.VarintLengthRISCV64",
    "Models.VarintLengthX86_64Trace",
    "Models.VarintPutX86_64",
    "Models.WakeAtRISCV64",
    "Models.YamuxHeaderX86_64Trace",
    "Proofs.Baseline",
    "Proofs.ConnHandleRISCV64Registers",
    "Proofs.MplexHeaderRISCV64",
    "Proofs.MplexHeaderRISCV64Boundary",
    "Proofs.MplexHeaderRISCV64Frame",
    "Proofs.ObservedRISCV64",
    "Proofs.RISCV64LinuxRAM",
    "Proofs.RISCV64LinuxRAMData",
    "Proofs.RoomRISCV64Steps",
    "Proofs.ShellAddressARM64Steps",
    "Proofs.ShellAddressRISCV64Control",
    "Proofs.ShellAddressRISCV64Operands",
    "Proofs.ShellAddressX86_64Steps",
    "Proofs.ShellEntryX86_64",
    "Proofs.ShellPollSetRISCV64Boundary",
    "Proofs.ShellPollSetRISCV64RAM",
    "Proofs.ShellRoomRISCV64Steps",
    "Proofs.ShellSizeARM64Steps",
    "Proofs.ShellSizeRISCV64RAM",
    "Proofs.ShellSizeRISCV64Steps",
    "Proofs.ShellSizeX86_64Steps",
    "Proofs.VarintLengthARM64",
    "Proofs.VarintLengthARM64Concurrency",
    "Proofs.VarintLengthRISCV64",
    "Proofs.VarintLengthRISCV64Concurrency",
    "Proofs.VarintLengthRISCV64Fetch",
    "Proofs.VarintLengthRISCV64Output",
    "Proofs.VarintLengthX86_64Concurrency",
    "Proofs.VarintPutRISCV64RAM",
    "Proofs.VarintPutX86_64",
    "Proofs.VarintPutX86_64Concurrency",
    "Proofs.WakeAtRISCV64RAM",
    "Reference.PeerAt",
    "Reference.QEvent",
    "Reference.ShellSize",
    "Reference.StreamAt",
    "Reference.VarintPut",
    "Requirements.QEventRISCV64",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ConnOut" then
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
    if len(prior) != 2546:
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

    nonce = args.trusted / "verification/noise-nonce"
    pinned = runpy.run_path(str(nonce / "check.py"))
    if NOISE_PIN not in (nonce / "lean/Imports/NOISE-PIN.md").read_text():
        raise SystemExit("unexpected Noise reference pin")
    pinned["check_vendor"](nonce)

    def compile_ref(module, sources):
        source = pinned["module_path"](sources, module)
        artifact = pinned["module_path"](modules, module, ".olean")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        for existing in artifact.parent.glob(artifact.stem + ".*"):
            existing.unlink()
        flags = []
        if setup := pinned["SETUPS"].get(module):
            header = root / "noise-imports.json"
            header.write_text(json.dumps({
                "name": module, "isModule": True, "importArts": {}, "dynlibs": [], "plugins": [],
                "options": {}, "imports": [
                    {"module": name, "importAll": False, "isExported": True, "isMeta": False}
                    for name in setup
                ],
            }))
            flags.append(f"--setup={header}")
        run(compiler + [f"--root={sources}", *flags, "-o", str(artifact), str(source)])

    for module in ("Compat.EthLibNoise", "Compat.EthLibPowMod"):
        compile_ref(module, nonce / "lean")
    for module in pinned["ETHLIB"]:
        compile_ref(module, nonce / "lean/Imports")
    print(f"ETHLIB PASS {NOISE_PIN}", flush=True)

    layers(EXPECTED, compile_reviewed)
    expected_roots = [module.replace("/", ".") for group in EXPECTED for module in group]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for path in [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]:
        for pattern in ["ConnOut*.olean*", *(f"{name}.olean*" for name in prior)]:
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
        filename = f"ConnOut{isa}Equal"
        prefix = f"Libp2p.ConnOut.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="conn-out-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
