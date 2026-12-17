#!/usr/bin/env python3
"""Check the stable peer score sorting Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/sort-score")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "0fc8f437cf306cea0704f8910ab30784596ee0dd"
PRIOR_CANDIDATE = "543e7fa91b14cf16c6b017deb066bedbef834214"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "IdLessRISCV64Decode", "IdLessRISCV64Interleavings",
     "IdxAddARM64Steps", "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings",
     "IdxFindReference", "IdxFindX86_64Steps", "KeepOutboundARM64Memory", "KeepOutboundPlan",
     "KeepOutboundRISCV64Decode", "KeepOutboundReference", "ListOutboundRISCV64Decode",
     "ListOutboundRISCV64Interleavings", "ListOutboundX86_64Steps", "MuxRstRISCV64Decode",
     "MuxRstRISCV64Interleavings", "MuxRstRISCV64RAM", "OnStreamCloseRISCV64Decode",
     "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference", "OnStreamCloseX86_64Steps",
     "PeerConnsRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "ShellLayoutReference",),
    ("BehaviourPenaltyRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds",
     "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundARM64Ranges", "KeepOutboundCursor", "KeepOutboundRISCV64Fetch",
     "ListOutboundRISCV64Fetch", "ListOutboundX86_64", "MuxRstRISCV64Fetch",
     "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments",
     "PeerConnsRISCV64Steps", "PeerEvictARM64Segments", "PeerEvictX86_64Segments",
     "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",),
    ("BehaviourPenaltyRISCV64Retire", "IdLessRISCV64Boundary", "IdxFindAccess", "IdxFindRISCV64RAM",
     "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "KeepOutboundARM64Array", "KeepOutboundWalk",
     "KeepOutboundX86_64Call", "ListOutboundRISCV64Boundary", "ListOutboundRISCV64Steps",
     "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps",
     "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready", "PeerConnsRISCV64RAM",
     "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps",),
    ("IdLessRISCV64Support", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "KeepOutboundSearch",
     "ListOutboundRISCV64", "MuxRstRISCV64Support", "OnStreamCloseARM64Frame",
     "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QStreamOfRISCV64Support", "SeenFindTransport",),
    ("IdxFindRISCV64Locality", "IdxFindX86_64Traverse", "KeepOutboundLoops",
     "KeepOutboundRISCV64Boundary", "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality",
     "PeerReleaseARM64Loop",),
    ("IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "KeepOutboundSimulation",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call",),
    ("IdxFindRISCV64Observations", "IdxFindRISCV64Scalar", "IdxFindX86_64Equal",
     "KeepOutboundRISCV64Steps", "KeepOutboundX86_64Ranges", "OnStreamCloseRISCV64Observations",
     "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal",),
    ("IdxFindRISCV64Ops", "KeepOutboundRISCV64Access", "KeepOutboundX86_64Memory",
     "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",),
    ("KeepOutboundRISCV64Memory", "OnStreamCloseRISCV64Return", "PeerEvictX86_64Setup",),
    ("KeepOutboundRISCV64BranchOps", "KeepOutboundRISCV64Move", "KeepOutboundRISCV64Spill",
     "OnStreamCloseRISCV64Ops",),
    ("KeepOutboundRISCV64Saved",),
    ("KeepOutboundRISCV64Data",),
    ("KeepOutboundRISCV64Restore",),
    ("KeepOutboundRISCV64Return",),
    ("KeepOutboundRISCV64Control",),
    ("KeepOutboundRISCV64Branch",),
    ("KeepOutboundRISCV64LoopState",),
    ("KeepOutboundRISCV64CellOps", "KeepOutboundRISCV64Regions",),
    ("KeepOutboundRISCV64CellRAM", "KeepOutboundRISCV64Cells",),
    ("KeepOutboundRISCV64CellState",),
)
EXPECTED = (
    ("Models/HandleX86_64", "Models/IdxFindRISCV64", "Models/KeepOutboundX86_64",
     "Models/ListOutboundARM64", "Models/ListOutboundX86_64", "Models/MplexHeaderX86_64",
     "Models/MsPutRISCV64", "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64",
     "Models/PeerConnsRISCV64", "Models/PeerReleaseRISCV64", "Models/QStreamOfRISCV64",
     "Models/RISCV64FFlags", "Models/TopicTidyRISCV64", "Models/VarintGetX86_64",
     "Models/VarintPutARM64", "Proofs/VarintPutRISCV64Concurrency", "Reference/AppStream",
     "Reference/Hash", "Reference/IdLess", "Reference/IdxAdd", "Reference/KeepOutbound",
     "Reference/McArgs", "Reference/MplexHeader", "Reference/MsPut", "Reference/MuxRst",
     "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellLayout",
     "Reference/SortScore", "Reference/TopicTidy", "Reference/VarintGet",),
    ("Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/KeepOutboundARM64",
     "Models/MplexHeaderARM64", "Models/MuxRstRISCV64RAM", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/SortScoreARM64", "Models/SortScoreX86_64",
     "Models/VarintGet", "Proofs/HandleX86_64Steps", "Proofs/MplexHeader",
     "Proofs/MplexHeaderRISCV64Concurrency", "Proofs/TopicTidyRISCV64Decode",
     "Proofs/VarintGetReference", "Reference/IdxFind", "Reference/OnStreamClose",
     "Reference/PeerEvict", "Reference/QStreamOf", "Requirements/IdLessRISCV64",
     "Requirements/ListOutboundARM64", "Requirements/ListOutboundX86_64", "Requirements/SortScore",),
    ("Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract",
     "Models/IdxFindX86_64", "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Proofs/MplexHeaderARM64",
     "Proofs/MplexHeaderRISCV64Execution", "Proofs/MplexHeaderX86_64", "Proofs/TopicTidyRISCV64Steps",
     "Proofs/VarintGetLoop", "Reference/SeenFind", "Requirements/KeepOutboundARM64",
     "Requirements/KeepOutboundRISCV64", "Requirements/KeepOutboundX86_64",
     "Requirements/MuxRstRISCV64", "Requirements/QStreamOfRISCV64", "Requirements/SortScorePlan",),
    ("Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/MuxRstRISCV64Schedule", "Models/OnStreamCloseARM64Contract",
     "Models/OnStreamCloseRISCV64Schedule", "Models/OnStreamCloseX86_64Contract",
     "Models/PeerEvictARM64", "Models/PeerEvictX86_64", "Models/QStreamOfRISCV64Schedule",
     "Models/SortScoreRISCV64", "Proofs/VarintGetX86_64", "Requirements/KeepOutboundARM64Entry",
     "Requirements/KeepOutboundRISCV64Access", "Requirements/KeepOutboundX86_64Entry",
     "Requirements/MplexHeaderRISCV64Equal", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal",),
    ("Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/SortScoreARM64Contract", "Models/SortScoreX86_64Contract",
     "Proofs/VarintGetX86_64Replay", "Requirements/IdxFindX86_64Equal",
     "Requirements/MsPutRISCV64Equal", "Requirements/OnStreamCloseARM64Equal",
     "Requirements/OnStreamCloseRISCV64Equal", "Requirements/OnStreamCloseX86_64Equal",),
    ("Models/SortScoreARM64Trace", "Models/SortScoreRISCV64Contract", "Models/SortScoreX86_64Trace",
     "Proofs/VarintGetX86_64Terminal",),
    ("Models/SortScoreRISCV64Trace", "Proofs/VarintGetX86_64Payload",
     "Requirements/SortScoreARM64Equal", "Requirements/SortScoreX86_64Equal",),
    ("Requirements/SortScoreRISCV64Equal",),
)
SUBMISSION = (
    ("SortScoreARM64Scalar", "SortScoreRISCV64Decode", "SortScoreReference", "SortScoreX86_64Steps",),
    ("SortScoreARM64ScalarCopy", "SortScoreARM64ScalarEntry", "SortScoreARM64ScalarInner",
     "SortScoreARM64ScalarKey", "SortScoreARM64ScalarOrder", "SortScoreARM64ScalarPrior",
     "SortScoreARM64ScalarShift", "SortScoreARM64ScalarSign", "SortScorePlan",
     "SortScoreRISCV64Fetch", "SortScoreX86_64Segments",),
    ("SortScoreARM64Steps", "SortScoreAddresses", "SortScoreRISCV64Boundary", "SortScoreX86_64Memory",),
    ("SortScoreARM64Segments", "SortScoreRISCV64Ops", "SortScoreX86_64Data",),
    ("SortScoreARM64Memory", "SortScoreRISCV64Recorded", "SortScoreX86_64Flow",),
    ("SortScoreARM64Data", "SortScoreRISCV64Control", "SortScoreX86_64Begin",
     "SortScoreX86_64NewNNaN", "SortScoreX86_64NewNeg", "SortScoreX86_64NewPNaN",
     "SortScoreX86_64NewPos", "SortScoreX86_64OldNNaN", "SortScoreX86_64OldNeg",
     "SortScoreX86_64OldPNaN", "SortScoreX86_64OldPos", "SortScoreX86_64Scaled",),
    ("SortScoreARM64Flow", "SortScoreRISCV64Data", "SortScoreX86_64Done", "SortScoreX86_64Keep",
     "SortScoreX86_64Pick", "SortScoreX86_64Prior", "SortScoreX86_64Put", "SortScoreX86_64Shift",),
    ("SortScoreARM64Begin", "SortScoreARM64NewNNaN", "SortScoreARM64NewNeg", "SortScoreARM64NewPNaN",
     "SortScoreARM64NewPos", "SortScoreARM64OldNNaN", "SortScoreARM64OldNeg", "SortScoreARM64OldPNaN",
     "SortScoreARM64OldPos", "SortScoreARM64Scaled", "SortScoreRISCV64Cells", "SortScoreX86_64Follow",),
    ("SortScoreARM64Done", "SortScoreARM64Keep", "SortScoreARM64Pick", "SortScoreARM64Prior",
     "SortScoreARM64Put", "SortScoreARM64Shift", "SortScoreRISCV64Flow", "SortScoreX86_64Equal",),
    ("SortScoreARM64Follow", "SortScoreRISCV64Done", "SortScoreRISCV64First", "SortScoreRISCV64Keep",
     "SortScoreRISCV64NewNNaN", "SortScoreRISCV64NewNeg", "SortScoreRISCV64NewPNaN",
     "SortScoreRISCV64NewPos", "SortScoreRISCV64OldNNaN", "SortScoreRISCV64OldNeg",
     "SortScoreRISCV64OldPNaN", "SortScoreRISCV64OldPos", "SortScoreRISCV64Pick",
     "SortScoreRISCV64Prior", "SortScoreRISCV64Put", "SortScoreRISCV64Shift", "SortScoreRISCV64Start",),
    ("SortScoreARM64Equal", "SortScoreRISCV64Follow",),
    ("SortScoreRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+EthLib.Networking.Encoding.Uvarint", "+X86.Effects", "+X86.Theorems", "+X86.SoftFloat", "+Arm64.Trusted.ISA.Float",
    "Models.GsReadyRISCV64",
    "Models.IdLessRISCV64",
    "Models.KeepOutboundRISCV64",
    "Models.ListOutboundRISCV64",
    "Models.ListOutboundRISCV64Schedule",
    "Models.QEventRISCV64",
    "Models.QEventRISCV64Schedule",
    "Models.RISCV64LinuxRAM",
    "Models.RISCV64Placement",
    "Models.ShellLayoutARM64",
    "Models.ShellLayoutRISCV64",
    "Models.ShellSizeRISCV64",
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
    "Proofs.VarintLengthRISCV64",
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
    "Reference.Stream",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.SortScore" then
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
    if len(prior) != 6677:
        raise SystemExit("unexpected previously verified provider set")
    if git(args.trusted, "ls-tree", args.revision, *providers, *prior):
        raise SystemExit("candidate provider source exists in the reviewed checkout")
    SHARED["check_prior_providers"](args.candidate, PRIOR_CANDIDATE, args.commit, prior)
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
            *mounts, image, "env", "LEAN_NUM_THREADS=2", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin", "LEAN_NUM_THREADS=2",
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

    imports = args.trusted / "verification/mplex-header/lean/Imports"
    for name, digest in (
        ("Base/ByteOrder", "79237e22bd0686015131334e403955e5b2e178dd89d391cb20aeede85fd92cfd"),
        ("Networking/Encoding/ByteReader", "194c3fedfeb3ea122144e086bd7e8e87ea1d8d7be6f28ea4fb6584811328f18f"),
        ("Networking/Libp2p/Mplex", "7278fe7f4447dde0d62cd83e9bf0a25c4723f579885909f7010f4b6455b5aa6d"),
    ):
        source = imports / f"EthLib/{name}.lean"
        if sha256(source.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"changed pinned EthLib source: {source}")
        artifact = modules / f"EthLib/{name}.olean"
        artifact.parent.mkdir(parents=True, exist_ok=True)
        run(compiler + [f"--root={imports}", "-o", str(artifact), str(source)])
        print(f"ETHLIB SOURCE PASS {name} {digest}", flush=True)

    proto = args.trusted / "verification/pb-varint/lean/Imports/EthLib/Networking/Encoding/Protobuf.lean"
    if sha256(proto.read_bytes()).hexdigest() != "183bcdaec93c6d18760acf79d342cce2afbd7cb113f053ef130189d710b3a682":
        raise SystemExit("changed pinned EthLib protobuf source")
    artifact = modules / "EthLib/Networking/Encoding/Protobuf.olean"
    artifact.parent.mkdir(parents=True, exist_ok=True)
    run(compiler + [f"--root={proto.parents[3]}", "-o", str(artifact), str(proto)])
    print("ETHLIB SOURCE PASS 1db5572e8a2fe0b0404741f619511cb9f2a496ef Protobuf", flush=True)

    layers(EXPECTED, compile_reviewed)
    expected_roots = [module.replace("/", ".") for group in EXPECTED for module in group]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for path in [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]:
        for pattern in [*(f"{name}.olean*" for name in PROVIDERS), *(f"{name}.olean*" for name in prior)]:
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
            "-DwarningAsError=true", "-Dexponentiation.threshold=2100", "-Dlinter.unusedSimpArgs=false", f"--root={staged_source}", "-o", str(artifact), str(candidate),
        ])
        if set(emitted.iterdir()) != {artifact} or not stat.S_ISREG(artifact.lstat().st_mode):
            raise SystemExit(f"unexpected candidate artifact from {filename}")
        shutil.copyfile(artifact, modules / "Proofs" / artifact.name)

    layers(SUPPORT, compile_candidate)
    layers(SUBMISSION, compile_candidate)

    def check_isa(isa):
        filename = f"SortScore{isa}Equal"
        prefix = f"Libp2p.SortScore.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="sort-score-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
