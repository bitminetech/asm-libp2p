#!/usr/bin/env python3
"""Check the connection release Equal theorems against an independently pinned closure."""

import argparse
from hashlib import sha256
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

HERE = Path("verification/conn-free")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "d22ceee22cd1c3ce46d92d1e030152ee2207d00a"
PRIOR_CANDIDATE = "978f9e56e94abeee06ee4ecfd18b64f181669b62"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("HeapFreeARM64Steps", "HeapFreeMetadata", "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique",
     "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxFindLayout",
     "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode", "MuxRstRISCV64Decode",
     "MuxRstRISCV64Interleavings", "MuxRstRISCV64RAM", "PeerEvictARM64Steps", "PeerEvictReference",
     "PeerEvictX86_64Steps", "PeerOtherX86_64Steps", "PeerReleaseRISCV64Decode",
     "PeerReleaseRISCV64Interleavings", "PeerReleaseReference", "QEventRISCV64Decode",
     "QEventRISCV64Interleavings", "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings",
     "ShellLayoutReference",),
    ("HeapFreeARM64Segments", "HeapFreeFields", "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch",
     "IdxAddARM64Frame", "IdxFindBounds", "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps",
     "IdxFindX86_64Locality", "IdxFindX86_64Segments", "KeepOutboundRISCV64Fetch",
     "ListOutboundRISCV64Fetch", "McSentX86_64Steps", "MuxRstRISCV64Fetch", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "PeerReleaseRISCV64Fetch", "PeerReleaseRISCV64Steps", "QEventRISCV64Fetch",
     "QStreamOfRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",),
    ("HeapFreeWords", "HeapFreeX86_64Effect", "IdLessRISCV64Boundary", "IdxFindAccess", "IdxFindRISCV64RAM",
     "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "ListOutboundRISCV64Steps", "MuxRstRISCV64Boundary",
     "MuxRstRISCV64Steps", "PeerReleaseARM64Steps", "PeerReleaseRISCV64RAM", "QEventRISCV64Boundary",
     "QEventRISCV64Steps", "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps",),
    ("HeapFreeRISCV64Boundary", "HeapFreeX86_64Steps0", "HeapFreeX86_64Steps1", "HeapFreeX86_64Steps2",
     "IdLessRISCV64Support", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "MuxRstRISCV64Support",
     "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule", "PeerReleaseRISCV64Boundary",
     "QEventRISCV64Support", "QStreamOfRISCV64Support", "SeenFindTransport",),
    ("HeapFreeX86_64Steps", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse",
     "KeepOutboundRISCV64Boundary", "PeerReleaseARM64Loop", "PeerReleaseRISCV64Locality",),
    ("HeapFreeX86_64Segments", "IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar",
     "PeerReleaseARM64Call", "PeerReleaseRISCV64Path",),
    ("IdxFindRISCV64Observations", "IdxFindRISCV64Scalar", "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps",
     "PeerReleaseARM64Equal", "PeerReleaseRISCV64Observations", "PeerReleaseRISCV64Scalar",),
    ("IdxFindRISCV64Ops", "KeepOutboundRISCV64Access", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",
     "PeerReleaseRISCV64State",),
    ("HeapFreeARM64Memory", "HeapFreeRISCV64Memory", "KeepOutboundRISCV64Memory", "PeerEvictX86_64Setup",),
    ("HeapFreeARM64ABI", "HeapFreeARM64Entry", "HeapFreeARM64Flags", "HeapFreeARM64Probe",
     "HeapFreeARM64Top", "HeapFreeRISCV64Ops", "HeapFreeX86_64Memory", "KeepOutboundRISCV64BranchOps",),
    ("HeapFreeARM64Detach00", "HeapFreeARM64Detach01", "HeapFreeARM64Detach10", "HeapFreeARM64Detach11",
     "HeapFreeARM64Insert0", "HeapFreeARM64Insert1", "HeapFreeARM64Setup", "HeapFreeRISCV64Recorded",
     "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1", "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1",
     "HeapFreeX86_64Leave", "HeapFreeX86_64Parts", "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1",
     "HeapFreeX86_64Setup", "HeapFreeX86_64Top0", "HeapFreeX86_64Top1",),
    ("HeapFreeARM64Walk", "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar", "HeapFreeX86_64Detach00",
     "HeapFreeX86_64Detach01", "HeapFreeX86_64Detach10", "HeapFreeX86_64Detach11", "HeapFreeX86_64Promote",),
    ("HeapFreeARM64Equal", "HeapFreeRISCV64Loop", "HeapFreeX86_64Walk",),
    ("HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1",
     "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10",
     "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0",
     "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0",
     "HeapFreeRISCV64Top1", "HeapFreeX86_64Equal",),
    ("HeapFreeRISCV64Walk",),
    ("HeapFreeRISCV64Finish",),
    ("HeapFreeRISCV64Safety",),
    ("HeapFreeRISCV64Equal",),
)
EXPECTED = (
    ("Models/IdxFindRISCV64", "Models/PeerReleaseRISCV64", "Reference/Hash", "Reference/HeapFree",
     "Reference/IdLess", "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs",
     "Reference/MuxRst", "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs",
     "Reference/ShellLayout",),
    ("Models/IdxAddARM64", "Models/PeerReleaseARM64", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64", "Reference/ConnFree", "Reference/IdxFind", "Reference/PeerEvict",
     "Reference/QStreamOf", "Requirements/HeapFree", "Requirements/IdLessRISCV64",
     "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstRISCV64",),
    ("Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract",
     "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64", "Models/MuxRstRISCV64Schedule",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Schedule",
     "Models/PeerReleaseX86_64Contract", "Reference/SeenFind", "Requirements/ConnFree",
     "Requirements/QStreamOfRISCV64",),
    ("Models/ConnFreeRISCV64", "Models/HeapFreeRISCV64", "Models/HeapFreeX86_64",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QStreamOfRISCV64Schedule", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract", "Models/HeapFreeX86_64Contract",
     "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract", "Requirements/IdxFindX86_64Equal",),
    ("Models/ConnFreeARM64", "Models/ConnFreeX86_64", "Models/HeapFreeARM64Path",
     "Models/HeapFreeRISCV64Path", "Requirements/HeapFreeX86_64Equal",),
    ("Models/ConnFreeARM64Contract", "Models/ConnFreeRISCV64Contract", "Models/ConnFreeX86_64Contract",
     "Requirements/HeapFreeARM64Equal", "Requirements/HeapFreeRISCV64Equal",),
    ("Requirements/ConnFreeARM64Equal", "Requirements/ConnFreeRISCV64Equal",
     "Requirements/ConnFreeX86_64Equal",),
)
SUBMISSION = (
    ("ConnFreeARM64Steps", "ConnFreeFields", "ConnFreeRISCV64Decode", "ConnFreeRISCV64Unique",
     "ConnFreeX86_64Steps",),
    ("ConnFreeARM64Segments", "ConnFreeRISCV64Fetch", "ConnFreeX86_64Segments",),
    ("ConnFreeARM64Memory", "ConnFreeRISCV64Boundary", "ConnFreeX86_64Memory",),
    ("ConnFreeARM64Setup", "ConnFreeRISCV64Memory", "ConnFreeX86_64Setup",),
    ("ConnFreeARM64Call", "ConnFreeRISCV64Ops", "ConnFreeX86_64Call",),
    ("ConnFreeARM64Restore", "ConnFreeRISCV64Recorded", "ConnFreeX86_64Restore",),
    ("ConnFreeARM64Equal", "ConnFreeRISCV64Frame", "ConnFreeX86_64Equal",),
    ("ConnFreeRISCV64Counter", "ConnFreeRISCV64Finish", "ConnFreeRISCV64Flag", "ConnFreeRISCV64Setup",),
    ("ConnFreeRISCV64Transfer",),
    ("ConnFreeRISCV64Nested",),
    ("ConnFreeRISCV64Call",),
    ("ConnFreeRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+X86.Effects", "+X86.Theorems",
    "Models.GsReadyRISCV64",
    "Models.IdLessRISCV64",
    "Models.KeepOutboundRISCV64",
    "Models.ListOutboundRISCV64",
    "Models.ListOutboundRISCV64Schedule",
    "Models.McSentX86_64",
    "Models.MuxRstRISCV64",
    "Models.MuxRstRISCV64RAM",
    "Models.PeerOtherX86_64",
    "Models.QEventRISCV64",
    "Models.QEventRISCV64Schedule",
    "Models.QStreamOfRISCV64",
    "Models.RISCV64Placement",
    "Models.ShellLayoutARM64",
    "Models.VarintLengthARM64",
    "Models.VarintLengthRISCV64",
    "Models.VarintPutX86_64",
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
    "Proofs.VarintGetRISCV64Steps",
    "Proofs.VarintLengthARM64",
    "Proofs.VarintLengthARM64Concurrency",
    "Proofs.VarintLengthRISCV64Concurrency",
    "Proofs.VarintLengthRISCV64Fetch",
    "Proofs.VarintLengthRISCV64Output",
    "Proofs.VarintPutRISCV64RAM",
    "Proofs.VarintPutX86_64",
    "Proofs.VarintPutX86_64Concurrency",
    "Proofs.WakeAtRISCV64RAM",
    "Reference.PeerAt",
    "Reference.QEvent",
    "Reference.ShellSize",
    "Reference.StreamAt",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ConnFree" then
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
    if len(prior) != 2707:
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

    upstream = args.trusted / "verification/mplex-header/lean/Imports/EthLib/Base/Bytes.lean"
    alias = args.trusted / "verification/noise-nonce/lean/Compat/EthLibNoise.lean"
    for source, digest in (
        (upstream, "2dfdb04016ba5e7516e3740e99ff9f2238c572e3df3896c851376bf35481984b"),
        (alias, "9b614d6aca4165855d62b7941566459a8ebb96f91949b9b5860db585f7d8a518"),
    ):
        if sha256(source.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"changed pinned reference input: {source}")
    header = upstream.read_bytes()
    if not re.match(rb"module\r?\n", header) or re.search(
        rb"^\s*(?:public |private )?import ", header, re.M
    ):
        raise SystemExit("unexpected EthLib.Base.Bytes import header")
    compatibility = modules / "Compat/EthLibNoise.olean"
    compatibility.parent.mkdir(parents=True)
    run(compiler + [f"--root={alias.parents[1]}", "-o", str(compatibility), str(alias)])
    setup = root / "EthLib.Base.Bytes.setup.json"
    setup.write_text(json.dumps({
        "name": "EthLib.Base.Bytes", "isModule": True, "importArts": {}, "dynlibs": [],
        "plugins": [], "options": {}, "imports": [
            {"module": name, "importAll": False, "isExported": True, "isMeta": False}
            for name in ("Init", "Compat.EthLibNoise")
        ],
    }, sort_keys=True) + "\n")
    artifact = modules / "EthLib/Base/Bytes.olean"
    artifact.parent.mkdir(parents=True, exist_ok=True)
    run(compiler + [f"--root={upstream.parents[2]}", f"--setup={setup}",
                    "-o", str(artifact), str(upstream)])
    print("ETHLIB SOURCE PASS 1db5572e8a2fe0b0404741f619511cb9f2a496ef EthLib.Base.Bytes", flush=True)

    layers(EXPECTED, compile_reviewed)
    expected_roots = [module.replace("/", ".") for group in EXPECTED for module in group]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for path in [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]:
        for pattern in ["ConnFree*.olean*", *(f"{name}.olean*" for name in prior)]:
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
        filename = f"ConnFree{isa}Equal"
        prefix = f"Libp2p.ConnFree.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="conn-free-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
