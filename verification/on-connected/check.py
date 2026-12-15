#!/usr/bin/env python3
"""Check the TCP upgrade Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/on-connected")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "7ee4f327206c52abb7c6d1b8540d69bbc53e78c3"
PRIOR_CANDIDATE = "43146f6924cc01ba71c4a1e340674389da03c922"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "ConnSendCloseReference", "HeapFreeMetadata", "HeapFreeRISCV64Decode",
     "HeapFreeRISCV64Unique", "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps",
     "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference",
     "IdxFindX86_64Steps", "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode", "MsPutRISCV64Decode",
     "MsPutRISCV64Interleavings", "MsPutReference", "MuxRstRISCV64Decode", "OnStreamCloseRISCV64Decode",
     "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference", "OnStreamCloseX86_64Steps",
     "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps", "PeerReleaseReference",
     "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QStreamOfRISCV64Decode",
     "QStreamOfRISCV64Interleavings", "RISCV64FFlags", "ShellLayoutReference",),
    ("BehaviourPenaltyRISCV64Fetch", "ConnProposeMuxerX86_64Steps", "HeapFreeFields",
     "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds",
     "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "MsPutRISCV64Fetch", "MsPutRISCV64Steps",
     "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps",
     "OnStreamCloseX86_64Segments", "PeerEvictARM64Segments", "PeerEvictX86_64Segments",
     "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",),
    ("BehaviourPenaltyRISCV64Retire", "HeapFreeWords", "IdLessRISCV64Boundary", "IdxFindAccess",
     "IdxFindRISCV64RAM", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "ListOutboundRISCV64Steps",
     "MsPutRISCV64RAM", "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM",
     "OnStreamCloseX86_64Ready", "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps",),
    ("HeapFreeRISCV64Boundary", "IdLessRISCV64Support", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes",
     "MsPutRISCV64Boundary", "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary",
     "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule", "QEventRISCV64Support", "QStreamOfRISCV64Support",
     "SeenFindTransport",),
    ("IdxFindRISCV64Locality", "IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary",
     "MsPutRISCV64Locality", "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality",
     "PeerReleaseARM64Loop",),
    ("IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "MsPutRISCV64Path",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call",),
    ("IdxFindRISCV64Observations", "IdxFindRISCV64Scalar", "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps",
     "MsPutRISCV64Observations", "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations",
     "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal",),
    ("IdxFindRISCV64Ops", "KeepOutboundRISCV64Access", "MsPutRISCV64Branches", "MsPutRISCV64Ops",
     "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",),
    ("HeapFreeRISCV64Memory", "KeepOutboundRISCV64Memory", "MsPutRISCV64Store",
     "OnStreamCloseRISCV64Return", "PeerEvictX86_64Setup",),
    ("KeepOutboundRISCV64BranchOps", "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops",),
    ("MsPutRISCV64Loop",),
    ("MsPutRISCV64Setup",),
    ("MsPutRISCV64Call",),
    ("MsPutRISCV64Equal",),
)
EXPECTED = (
    ("Models/IdxFindRISCV64", "Models/OnStreamCloseRISCV64", "Models/PeerReleaseRISCV64",
     "Reference/AppStream", "Reference/Hash", "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd",
     "Reference/KeepOutbound", "Reference/McArgs", "Reference/MsPut", "Reference/MuxRst",
     "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellEvent",
     "Reference/ShellLayout",),
    ("Models/IdxAddARM64", "Models/MsPutRISCV64Contract", "Models/PeerReleaseARM64",
     "Models/PeerReleaseRISCV64Contract", "Models/PeerReleaseX86_64", "Reference/ConnProposeMuxer",
     "Reference/ConnSendClose", "Reference/IdxFind", "Reference/OnConnected", "Reference/OnStreamClose",
     "Reference/PeerEvict", "Reference/QStreamOf", "Reference/StreamReset", "Requirements/HeapFree",
     "Requirements/IdLessRISCV64", "Requirements/KeepOutboundRISCV64",),
    ("Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract",
     "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64", "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseX86_64Contract", "Reference/SeenFind",
     "Requirements/ConnSendClose", "Requirements/OnConnected", "Requirements/QStreamOfRISCV64",
     "Requirements/StreamReset",),
    ("Models/HeapFreeRISCV64", "Models/HeapFreeX86_64", "Models/IdxFindRISCV64Schedule",
     "Models/IdxFindX86_64Contract", "Models/OnConnectedRISCV64", "Models/OnStreamCloseARM64Contract",
     "Models/OnStreamCloseRISCV64Schedule", "Models/OnStreamCloseX86_64Contract", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QStreamOfRISCV64Schedule", "Requirements/MsPutRISCV64Equal",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract", "Models/HeapFreeX86_64Contract",
     "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract", "Requirements/IdxFindX86_64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal",),
    ("Models/ConnProposeMuxerX86_64", "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path",
     "Models/OnConnectedARM64", "Models/OnConnectedX86_64", "Models/StreamResetARM64",
     "Models/StreamResetX86_64", "Requirements/HeapFreeX86_64Equal",),
    ("Models/OnConnectedRISCV64Contract", "Models/StreamResetARM64Contract",
     "Models/StreamResetX86_64Contract", "Requirements/HeapFreeARM64Equal",
     "Requirements/HeapFreeRISCV64Equal",),
    ("Models/OnConnectedARM64Contract", "Models/OnConnectedX86_64Contract",
     "Requirements/OnConnectedRISCV64Equal",),
    ("Requirements/OnConnectedARM64Equal", "Requirements/OnConnectedX86_64Equal",),
)
SUBMISSION = (
    ("OnConnectedARM64Steps", "OnConnectedRISCV64Decode", "OnConnectedRISCV64Unique",
     "OnConnectedReference", "OnConnectedX86_64Steps",),
    ("OnConnectedARM64Segments", "OnConnectedGeometry", "OnConnectedRISCV64Fetch",
     "OnConnectedX86_64Segments",),
    ("OnConnectedARM64Memory", "OnConnectedRISCV64Boundary", "OnConnectedX86_64Memory",),
    ("OnConnectedARM64Full", "OnConnectedARM64Loop", "OnConnectedARM64Outside", "OnConnectedARM64Prefix",
     "OnConnectedARM64Quic", "OnConnectedARM64Stale", "OnConnectedRISCV64Memory", "OnConnectedX86_64Full",
     "OnConnectedX86_64Loop", "OnConnectedX86_64Outside", "OnConnectedX86_64Prefix",
     "OnConnectedX86_64Quic", "OnConnectedX86_64Stale",),
    ("OnConnectedARM64Tail", "OnConnectedRISCV64Ops", "OnConnectedX86_64Tail",),
    ("OnConnectedARM64Equal", "OnConnectedRISCV64Recorded", "OnConnectedX86_64Equal",),
    ("OnConnectedRISCV64Branch",),
    ("OnConnectedRISCV64Ready",),
    ("OnConnectedRISCV64Begincopy", "OnConnectedRISCV64Byte", "OnConnectedRISCV64Finish",
     "OnConnectedRISCV64Outside", "OnConnectedRISCV64Quic", "OnConnectedRISCV64Safe",
     "OnConnectedRISCV64Shortbuffer", "OnConnectedRISCV64Stale",),
    ("OnConnectedRISCV64Step",),
    ("OnConnectedRISCV64Loop",),
    ("OnConnectedRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+X86.Effects", "+X86.Theorems",
    "Models.BehaviourPenaltyRISCV64",
    "Models.GsReadyRISCV64",
    "Models.IdLessRISCV64",
    "Models.KeepOutboundRISCV64",
    "Models.ListOutboundRISCV64",
    "Models.ListOutboundRISCV64Schedule",
    "Models.MsPutRISCV64",
    "Models.MuxRstRISCV64",
    "Models.MuxRstRISCV64RAM",
    "Models.QEventRISCV64",
    "Models.QEventRISCV64Schedule",
    "Models.QStreamOfRISCV64",
    "Models.RISCV64FFlags",
    "Models.RISCV64Placement",
    "Models.ShellLayoutARM64",
    "Models.VarintLengthARM64",
    "Models.VarintLengthRISCV64",
    "Models.VarintPutX86_64",
    "Models.YamuxHeaderRISCV64",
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
    "Proofs.SlotARM64Steps",
    "Proofs.SlotRISCV64Steps",
    "Proofs.SlotReference",
    "Proofs.SlotX86_64Steps",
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
    "Reference.Conn",
    "Reference.PeerAt",
    "Reference.QEvent",
    "Reference.ShellSize",
    "Reference.Stream",
    "Reference.StreamAt",
    "Reference.VarintPut",
    "Requirements.NoiseOut",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.OnConnected" then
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
    if len(prior) != 2999:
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

    for name, digest in (
        ("Varint", "24c8aeb8d3eb1606fef7c4e574c6ebe6010b7ab622d4a255130b7c2f4df7958f"),
        ("Uvarint", "0ddc4222ed8f78c03623833fd6dbe86da59f5b2bb97bdcbf9ad152a46882bc05"),
    ):
        source = args.trusted / f"lean/Imports/ethlib/EthLib/Networking/Encoding/{name}.lean"
        if sha256(source.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"changed pinned encoder: {source}")
    print("ETHLIB SOURCE PASS 1db5572e8a2fe0b0404741f619511cb9f2a496ef Varint Uvarint", flush=True)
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
        for pattern in ["OnConnected*.olean*", *(f"{name}.olean*" for name in prior)]:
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
        filename = f"OnConnected{isa}Equal"
        prefix = f"Libp2p.OnConnected.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="on-connected-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
