#!/usr/bin/env python3
"""Check the socket disposal and Winsock cleanup Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/shell-close")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64Linux", "ARM64MacOS", "ARM64Windows", "X86_64Linux", "X86_64MacOS", "X86_64Windows", "RISCV64")
PRIOR_EXPECTED = "09b2a783bb2bfdae53732740ff836a0a5759a692"
PRIOR_CANDIDATE = "f2530ad9df72abdeaaa1bf5c47a97d2655ee9585"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("IdxAddARM64Steps", "IdxFindLayout", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "ShellConnEventReference",
     "ShellLayoutRISCV64Decode", "ShellLayoutRISCV64Interleavings", "ShellLayoutReference",
     "ShellWsaEndARM64Steps", "ShellWsaEndX86_64Effect",),
    ("IdxAddARM64Frame", "IdxFindBounds", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "PeerEvictARM64Segments", "PeerEvictX86_64Segments",
     "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",
     "ShellLayoutRISCV64Fetch", "ShellLayoutRISCV64Steps", "ShellWsaEndARM64Segments",
     "ShellWsaEndX86_64Segments",),
    ("IdxFindAccess", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "PeerReleaseARM64Steps",
     "QEventRISCV64Boundary", "QEventRISCV64Steps", "QStreamOfRISCV64Boundary",
     "QStreamOfRISCV64Steps", "ShellLayoutRISCV64RAM",),
    ("IdxFindX86_64Bytes", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QStreamOfRISCV64Support", "SeenFindTransport",
     "ShellLayoutRISCV64Scalar",),
    ("IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary", "PeerReleaseARM64Loop",
     "ShellLayoutRISCV64Boundary",),
    ("IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "PeerReleaseARM64Call",
     "ShellLayoutRISCV64Locality",),
    ("IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "PeerReleaseARM64Equal",
     "ShellLayoutRISCV64Path",),
    ("KeepOutboundRISCV64Access", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",
     "ShellLayoutRISCV64Equal",),
    ("KeepOutboundRISCV64Memory", "ShellWsaEndARM64Memory", "ShellWsaEndX86_64Send",),
    ("KeepOutboundRISCV64BranchOps", "ShellWsaEndARM64Send", "ShellWsaEndX86_64Receive",),
    ("ShellWsaEndARM64Receive", "ShellWsaEndX86_64Equal",),
    ("ShellWsaEndARM64Equal",),
)
EXPECTED = (
    ("Models/MuxRstRISCV64", "Models/QStreamOfRISCV64", "Models/ShellCloseRISCV64", "Reference/Hash",
     "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs", "Reference/PeerRelease",
     "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellConnEvent",
     "Reference/ShellLayout", "Reference/ShellWsaEnd",),
    ("Models/IdxAddARM64", "Models/MuxRstRISCV64RAM", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/ShellLayoutRISCV64Call", "Models/ShellWsaEndARM64",
     "Models/ShellWsaEndX86_64", "Reference/IdxFind", "Reference/PeerEvict", "Reference/QStreamOf",
     "Reference/ShellClose",),
    ("Models/IdxAddARM64Contract", "Models/IdxFindX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/ShellCloseARM64Linux", "Models/ShellCloseARM64MacOS",
     "Models/ShellCloseARM64Windows", "Models/ShellCloseRISCV64Contract",
     "Models/ShellCloseX86_64Linux", "Models/ShellCloseX86_64MacOS", "Models/ShellCloseX86_64Windows",
     "Models/ShellLayoutRISCV64Schedule", "Reference/SeenFind", "Requirements/KeepOutboundRISCV64",
     "Requirements/QStreamOfRISCV64",),
    ("Models/IdxFindX86_64Contract", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/QStreamOfRISCV64Schedule", "Models/ShellCloseRISCV64Schedule",
     "Models/ShellCloseX86_64LinuxContract", "Models/ShellCloseX86_64MacOSContract",
     "Models/ShellCloseX86_64WindowsContract", "Models/ShellWsaEndX86_64Contract",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/ShellLayoutRISCV64Equal",),
    ("Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/ShellCloseARM64LinuxRun", "Models/ShellCloseARM64MacOSRun",
     "Models/ShellCloseARM64WindowsRun", "Models/ShellCloseRISCV64Trace",
     "Models/ShellCloseX86_64LinuxBoundary", "Models/ShellCloseX86_64MacOSBoundary",
     "Models/ShellCloseX86_64WindowsBoundary", "Models/ShellWsaEndARM64Run",
     "Requirements/IdxFindX86_64Equal", "Requirements/ShellWsaEndX86_64Equal",),
    ("Models/ShellCloseARM64LinuxBoundary", "Models/ShellCloseARM64MacOSBoundary",
     "Models/ShellCloseX86_64LinuxTrace", "Models/ShellCloseX86_64MacOSTrace",
     "Models/ShellCloseX86_64WindowsTrace", "Models/ShellWsaEndARM64Contract",
     "Requirements/ShellCloseRISCV64Equal",),
    ("Models/ShellCloseARM64LinuxTrace", "Models/ShellCloseARM64MacOSTrace",
     "Models/ShellCloseARM64WindowsBoundary", "Models/ShellCloseX86_64LinuxWalk",
     "Models/ShellCloseX86_64MacOSWalk", "Models/ShellCloseX86_64WindowsPlatform",
     "Models/ShellCloseX86_64WindowsWalk", "Requirements/ShellWsaEndARM64Equal",),
    ("Models/ShellCloseARM64LinuxWalk", "Models/ShellCloseARM64MacOSWalk",
     "Models/ShellCloseARM64WindowsTrace", "Requirements/ShellCloseX86_64LinuxEqual",
     "Requirements/ShellCloseX86_64MacOSEqual", "Requirements/ShellCloseX86_64WindowsEqual",),
    ("Models/ShellCloseARM64WindowsPlatform", "Models/ShellCloseARM64WindowsWalk",
     "Requirements/ShellCloseARM64LinuxEqual", "Requirements/ShellCloseARM64MacOSEqual",),
    ("Requirements/ShellCloseARM64WindowsEqual",),
)
SUBMISSION = (
    ("ShellCloseARM64LinuxSteps", "ShellCloseARM64MacOSSteps", "ShellCloseARM64WindowsSteps",
     "ShellCloseBounds", "ShellCloseRISCV64Decode", "ShellCloseRISCV64Interleavings",
     "ShellCloseX86_64LinuxEffect", "ShellCloseX86_64MacOSEffect", "ShellCloseX86_64WindowsEffect",),
    ("ShellCloseARM64LinuxSegments", "ShellCloseARM64MacOSSegments", "ShellCloseARM64WindowsSegments",
     "ShellClosePosition", "ShellCloseRISCV64Fetch", "ShellCloseRISCV64Steps",
     "ShellCloseX86_64LinuxSegments", "ShellCloseX86_64MacOSSegments",
     "ShellCloseX86_64WindowsSegments",),
    ("ShellCloseARM64LinuxMemory", "ShellCloseARM64MacOSMemory", "ShellCloseARM64WindowsMemory",
     "ShellCloseRISCV64RAM", "ShellCloseX86_64LinuxMemory", "ShellCloseX86_64MacOSMemory",
     "ShellCloseX86_64WindowsMemory",),
    ("ShellCloseARM64LinuxEnter", "ShellCloseARM64MacOSEnter", "ShellCloseARM64WindowsEnter",
     "ShellCloseRISCV64Boundary", "ShellCloseX86_64LinuxEnter", "ShellCloseX86_64MacOSEnter",
     "ShellCloseX86_64WindowsEnter",),
    ("ShellCloseARM64LinuxScan", "ShellCloseARM64MacOSScan", "ShellCloseARM64WindowsScan",
     "ShellCloseRISCV64Locality", "ShellCloseX86_64LinuxScan", "ShellCloseX86_64MacOSScan",
     "ShellCloseX86_64WindowsScan",),
    ("ShellCloseARM64LinuxControl", "ShellCloseARM64MacOSControl", "ShellCloseARM64WindowsControl",
     "ShellCloseRISCV64Path", "ShellCloseX86_64LinuxControl", "ShellCloseX86_64MacOSControl",
     "ShellCloseX86_64WindowsControl",),
    ("ShellCloseARM64LinuxSwitch", "ShellCloseARM64MacOSSwitch", "ShellCloseARM64WindowsSwitch",
     "ShellCloseRISCV64Observations", "ShellCloseRISCV64Scalar", "ShellCloseX86_64LinuxSwitch",
     "ShellCloseX86_64MacOSSwitch", "ShellCloseX86_64WindowsSwitch",),
    ("ShellCloseARM64LinuxCache", "ShellCloseARM64MacOSCache", "ShellCloseARM64WindowsCache",
     "ShellCloseRISCV64Branches", "ShellCloseRISCV64Ops", "ShellCloseRISCV64Store",
     "ShellCloseX86_64LinuxCache", "ShellCloseX86_64MacOSCache", "ShellCloseX86_64WindowsCache",),
    ("ShellCloseARM64LinuxSend", "ShellCloseARM64MacOSSend", "ShellCloseARM64WindowsSend",
     "ShellCloseRISCV64Return", "ShellCloseX86_64LinuxSend", "ShellCloseX86_64MacOSSend",
     "ShellCloseX86_64WindowsSend",),
    ("ShellCloseARM64LinuxNative", "ShellCloseARM64MacOSNative", "ShellCloseARM64WindowsNative",
     "ShellCloseRISCV64Control", "ShellCloseX86_64LinuxNative", "ShellCloseX86_64MacOSNative",
     "ShellCloseX86_64WindowsNative",),
    ("ShellCloseARM64LinuxTrack", "ShellCloseARM64MacOSTrack", "ShellCloseARM64WindowsTrack",
     "ShellCloseRISCV64Memory", "ShellCloseX86_64LinuxTrack", "ShellCloseX86_64MacOSTrack",
     "ShellCloseX86_64WindowsTrack",),
    ("ShellCloseARM64LinuxWalk", "ShellCloseARM64MacOSWalk", "ShellCloseARM64WindowsWalk",
     "ShellCloseRISCV64Check", "ShellCloseRISCV64Done", "ShellCloseRISCV64Enter",
     "ShellCloseRISCV64Flat", "ShellCloseRISCV64Gap", "ShellCloseRISCV64Headfixed",
     "ShellCloseRISCV64Headrecord", "ShellCloseRISCV64Leave", "ShellCloseRISCV64Record",
     "ShellCloseRISCV64Reload", "ShellCloseRISCV64Send", "ShellCloseRISCV64Switch",
     "ShellCloseRISCV64Tick", "ShellCloseRISCV64Track", "ShellCloseX86_64LinuxWalk",
     "ShellCloseX86_64MacOSWalk", "ShellCloseX86_64WindowsWalk",),
    ("ShellCloseARM64LinuxLeave", "ShellCloseARM64MacOSLeave", "ShellCloseARM64WindowsLeave",
     "ShellCloseRISCV64Hold", "ShellCloseX86_64LinuxLeave", "ShellCloseX86_64MacOSLeave",
     "ShellCloseX86_64WindowsLeave",),
    ("ShellCloseARM64LinuxCommon", "ShellCloseARM64MacOSCommon", "ShellCloseARM64WindowsPlatform",
     "ShellCloseRISCV64Visit", "ShellCloseX86_64LinuxCommon", "ShellCloseX86_64MacOSCommon",
     "ShellCloseX86_64WindowsPlatform",),
    ("ShellCloseARM64LinuxEqual", "ShellCloseARM64MacOSEqual", "ShellCloseARM64WindowsCommon",
     "ShellCloseRISCV64Advance", "ShellCloseX86_64LinuxEqual", "ShellCloseX86_64MacOSEqual",
     "ShellCloseX86_64WindowsCommon",),
    ("ShellCloseARM64WindowsShutdown", "ShellCloseRISCV64Native", "ShellCloseX86_64WindowsShutdown",),
    ("ShellCloseARM64WindowsEqual", "ShellCloseRISCV64Walk", "ShellCloseX86_64WindowsEqual",),
    ("ShellCloseRISCV64Summary",),
    ("ShellCloseRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ShellClose" then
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
    if len(prior) != 7396:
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
        filename = f"ShellClose{isa}Equal"
        platform = next((os for os in ("Linux", "MacOS", "Windows") if isa.endswith(os)), "")
        prefix = f"Libp2p.ShellClose.{isa.removesuffix(platform)}" + ("." + platform if platform else "")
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

    with ThreadPoolExecutor(max_workers=7) as workers:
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
    with tempfile.TemporaryDirectory(prefix="shell-close-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
