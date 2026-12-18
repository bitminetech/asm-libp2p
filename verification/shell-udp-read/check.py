#!/usr/bin/env python3
"""Check the UDP receive and datagram publication Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/shell-udp-read")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64Linux", "ARM64MacOS", "ARM64Windows", "X86_64Linux", "X86_64MacOS", "X86_64Windows", "RISCV64")
PRIOR_EXPECTED = "e13cd07e698056db9964991268a7a2147fb203f6"
PRIOR_CANDIDATE = "1140e766d2eee338939ebb6c7b857b5301cda061"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("IdxAddARM64Steps", "IdxFindLayout", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "ShellConnEventReference",
     "ShellLayoutRISCV64Decode", "ShellLayoutRISCV64Interleavings", "ShellLayoutReference",),
    ("IdxAddARM64Frame", "IdxFindBounds", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "PeerEvictARM64Segments", "PeerEvictX86_64Segments",
     "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",
     "ShellLayoutRISCV64Fetch", "ShellLayoutRISCV64Steps",),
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
    ("KeepOutboundRISCV64Memory",),
    ("KeepOutboundRISCV64BranchOps",),
)
EXPECTED = (
    ("Models/MuxRstRISCV64", "Models/QStreamOfRISCV64", "Models/ShellUdpReadRISCV64",
     "Proofs/ShellAddressRISCV64Validate", "Proofs/ShellAddressX86_64Validate",
     "Proofs/ShellSockaddrARM64Memory", "Proofs/ShellSockaddrRISCV64Prepare", "Reference/Hash",
     "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs", "Reference/PeerRelease",
     "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellConnEvent",
     "Reference/ShellLayout", "Reference/ShellUdpRead", "Reference/ShellWsaEnd",
     "Requirements/ShellAddressARM64Equal", "Requirements/ShellAddressRISCV64Equal",
     "Requirements/ShellAddressX86_64Equal",),
    ("Models/IdxAddARM64", "Models/MuxRstRISCV64RAM", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/ShellLayoutRISCV64Call", "Models/ShellUdpReadARM64Linux",
     "Models/ShellUdpReadARM64MacOS", "Models/ShellUdpReadARM64Windows", "Models/ShellUdpReadPlan",
     "Models/ShellUdpReadX86_64Linux", "Models/ShellUdpReadX86_64MacOS",
     "Models/ShellUdpReadX86_64Windows", "Models/ShellWsaEndARM64", "Models/ShellWsaEndX86_64",
     "Proofs/ShellAddressARM64Path", "Proofs/ShellAddressRISCV64Fields",
     "Proofs/ShellAddressX86_64Finish", "Reference/IdxFind", "Reference/PeerEvict",
     "Reference/QStreamOf",),
    ("Models/IdxAddARM64Contract", "Models/IdxFindX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/ShellLayoutRISCV64Schedule",
     "Models/ShellUdpReadRISCV64Contract", "Proofs/ShellAddressARM64Validate",
     "Proofs/ShellAddressRISCV64IPv6", "Proofs/ShellAddressX86_64Body", "Reference/SeenFind",
     "Requirements/KeepOutboundRISCV64", "Requirements/QStreamOfRISCV64",),
    ("Models/IdxFindX86_64Contract", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/QStreamOfRISCV64Schedule", "Models/ShellUdpReadRISCV64Schedule",
     "Models/ShellUdpReadX86_64LinuxContract", "Models/ShellUdpReadX86_64MacOSContract",
     "Models/ShellUdpReadX86_64WindowsContract", "Models/ShellWsaEndX86_64Contract",
     "Proofs/ShellAddressARM64Finish", "Proofs/ShellAddressARM64IPv4",
     "Proofs/ShellAddressRISCV64Finish", "Proofs/ShellAddressX86_64Execution",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/ShellLayoutRISCV64Equal",),
    ("Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/ShellUdpReadARM64LinuxRun", "Models/ShellUdpReadARM64MacOSRun",
     "Models/ShellUdpReadARM64WindowsRun", "Models/ShellUdpReadRISCV64Dispatch",
     "Models/ShellUdpReadX86_64LinuxBoundary", "Models/ShellUdpReadX86_64MacOSBoundary",
     "Models/ShellUdpReadX86_64WindowsBoundary", "Models/ShellWsaEndARM64Run",
     "Proofs/ShellAddressARM64IPv6", "Proofs/ShellAddressRISCV64Execution",
     "Proofs/ShellAddressX86_64Concurrency", "Requirements/IdxFindX86_64Equal",),
    ("Models/ShellUdpReadARM64LinuxBoundary", "Models/ShellUdpReadARM64MacOSBoundary",
     "Models/ShellUdpReadRISCV64Native", "Models/ShellUdpReadX86_64LinuxTrace",
     "Models/ShellUdpReadX86_64MacOSTrace", "Models/ShellUdpReadX86_64WindowsTrace",
     "Models/ShellWsaEndARM64Contract", "Proofs/ShellAddressARM64Execution",
     "Proofs/ShellAddressRISCV64Equal", "Proofs/ShellAddressX86_64Equal",),
    ("Models/ShellUdpReadARM64LinuxTrace", "Models/ShellUdpReadARM64MacOSTrace",
     "Models/ShellUdpReadARM64WindowsBoundary", "Models/ShellUdpReadRISCV64Cycle",
     "Models/ShellUdpReadX86_64LinuxNative", "Models/ShellUdpReadX86_64MacOSNative",
     "Models/ShellUdpReadX86_64WindowsNative", "Proofs/ShellAddressARM64Locality",),
    ("Models/ShellUdpReadARM64LinuxNative", "Models/ShellUdpReadARM64MacOSNative",
     "Models/ShellUdpReadARM64WindowsTrace", "Models/ShellUdpReadX86_64LinuxAccess",
     "Models/ShellUdpReadX86_64MacOSAccess", "Models/ShellUdpReadX86_64WindowsAccess",
     "Proofs/ShellAddressARM64Concurrency", "Requirements/ShellUdpReadRISCV64Equal",),
    ("Models/ShellUdpReadARM64LinuxAccess", "Models/ShellUdpReadARM64MacOSAccess",
     "Models/ShellUdpReadARM64WindowsNative", "Models/ShellUdpReadX86_64LinuxConverted",
     "Models/ShellUdpReadX86_64MacOSConverted", "Models/ShellUdpReadX86_64WindowsConverted",
     "Proofs/ShellAddressARM64Equal",),
    ("Models/ShellUdpReadARM64LinuxConverted", "Models/ShellUdpReadARM64MacOSConverted",
     "Models/ShellUdpReadARM64WindowsAccess", "Models/ShellUdpReadX86_64LinuxDispatch",
     "Models/ShellUdpReadX86_64MacOSDispatch", "Models/ShellUdpReadX86_64WindowsDispatch",),
    ("Models/ShellUdpReadARM64LinuxDispatch", "Models/ShellUdpReadARM64MacOSDispatch",
     "Models/ShellUdpReadARM64WindowsConverted", "Requirements/ShellUdpReadX86_64LinuxEqual",
     "Requirements/ShellUdpReadX86_64MacOSEqual", "Requirements/ShellUdpReadX86_64WindowsEqual",),
    ("Models/ShellUdpReadARM64WindowsDispatch", "Requirements/ShellUdpReadARM64LinuxEqual",
     "Requirements/ShellUdpReadARM64MacOSEqual",),
    ("Requirements/ShellUdpReadARM64WindowsEqual",),
)
SUBMISSION = (
    ("ShellUdpReadARM64LinuxSteps", "ShellUdpReadARM64MacOSSteps", "ShellUdpReadARM64WindowsSteps",
     "ShellUdpReadPlan", "ShellUdpReadRISCV64Decode", "ShellUdpReadRISCV64Interleavings",
     "ShellUdpReadX86_64LinuxEffect", "ShellUdpReadX86_64MacOSEffect",
     "ShellUdpReadX86_64WindowsEffect",),
    ("ShellUdpReadARM64LinuxSegments", "ShellUdpReadARM64MacOSSegments",
     "ShellUdpReadARM64WindowsSegments", "ShellUdpReadRISCV64Fetch", "ShellUdpReadRISCV64Steps",
     "ShellUdpReadSize", "ShellUdpReadX86_64LinuxSegments", "ShellUdpReadX86_64MacOSSegments",
     "ShellUdpReadX86_64WindowsSegments",),
    ("ShellUdpReadARM64LinuxMemory", "ShellUdpReadARM64MacOSMemory", "ShellUdpReadARM64WindowsMemory",
     "ShellUdpReadRISCV64RAM", "ShellUdpReadX86_64LinuxMemory", "ShellUdpReadX86_64MacOSMemory",
     "ShellUdpReadX86_64WindowsMemory",),
    ("ShellUdpReadARM64LinuxSave", "ShellUdpReadARM64MacOSSave", "ShellUdpReadARM64WindowsSave",
     "ShellUdpReadRISCV64Boundary", "ShellUdpReadX86_64LinuxSave", "ShellUdpReadX86_64MacOSSave",
     "ShellUdpReadX86_64WindowsSave",),
    ("ShellUdpReadARM64LinuxLeave", "ShellUdpReadARM64MacOSLeave", "ShellUdpReadARM64WindowsLeave",
     "ShellUdpReadRISCV64Locality", "ShellUdpReadX86_64LinuxLeave", "ShellUdpReadX86_64MacOSLeave",
     "ShellUdpReadX86_64WindowsLeave",),
    ("ShellUdpReadARM64LinuxStart", "ShellUdpReadARM64MacOSStart", "ShellUdpReadARM64WindowsStart",
     "ShellUdpReadRISCV64Path", "ShellUdpReadX86_64LinuxStart", "ShellUdpReadX86_64MacOSStart",
     "ShellUdpReadX86_64WindowsStart",),
    ("ShellUdpReadARM64LinuxPrepare", "ShellUdpReadARM64MacOSPrepare",
     "ShellUdpReadARM64WindowsPrepare", "ShellUdpReadRISCV64Observations",
     "ShellUdpReadRISCV64Scalar", "ShellUdpReadX86_64LinuxPrepare", "ShellUdpReadX86_64MacOSPrepare",
     "ShellUdpReadX86_64WindowsPrepare",),
    ("ShellUdpReadARM64LinuxResult", "ShellUdpReadARM64MacOSResult", "ShellUdpReadARM64WindowsResult",
     "ShellUdpReadRISCV64Branches", "ShellUdpReadRISCV64Ops", "ShellUdpReadRISCV64Store",
     "ShellUdpReadX86_64LinuxResult", "ShellUdpReadX86_64MacOSResult",
     "ShellUdpReadX86_64WindowsResult",),
    ("ShellUdpReadARM64LinuxWorkspace", "ShellUdpReadARM64MacOSWorkspace",
     "ShellUdpReadARM64WindowsWorkspace", "ShellUdpReadRISCV64Return",
     "ShellUdpReadX86_64LinuxWorkspace", "ShellUdpReadX86_64MacOSWorkspace",
     "ShellUdpReadX86_64WindowsWorkspace",),
    ("ShellUdpReadARM64LinuxRecord", "ShellUdpReadARM64MacOSRecord", "ShellUdpReadARM64WindowsRecord",
     "ShellUdpReadRISCV64Control", "ShellUdpReadX86_64LinuxRecord", "ShellUdpReadX86_64MacOSRecord",
     "ShellUdpReadX86_64WindowsRecord",),
    ("ShellUdpReadARM64LinuxReady", "ShellUdpReadARM64MacOSReady", "ShellUdpReadARM64WindowsReady",
     "ShellUdpReadRISCV64Memory", "ShellUdpReadX86_64LinuxReady", "ShellUdpReadX86_64MacOSReady",
     "ShellUdpReadX86_64WindowsReady",),
    ("ShellUdpReadARM64LinuxReply", "ShellUdpReadARM64MacOSReply", "ShellUdpReadARM64WindowsReply",
     "ShellUdpReadRISCV64Address", "ShellUdpReadRISCV64Enter", "ShellUdpReadRISCV64Index",
     "ShellUdpReadRISCV64Leave", "ShellUdpReadRISCV64Ok", "ShellUdpReadRISCV64Publish",
     "ShellUdpReadRISCV64Receive", "ShellUdpReadRISCV64Record", "ShellUdpReadRISCV64Result",
     "ShellUdpReadRISCV64Room", "ShellUdpReadX86_64LinuxReply", "ShellUdpReadX86_64MacOSReply",
     "ShellUdpReadX86_64WindowsReply",),
    ("ShellUdpReadARM64LinuxBridge", "ShellUdpReadARM64MacOSBridge", "ShellUdpReadARM64WindowsBridge",
     "ShellUdpReadRISCV64Frame", "ShellUdpReadX86_64LinuxBridge", "ShellUdpReadX86_64MacOSBridge",
     "ShellUdpReadX86_64WindowsBridge",),
    ("ShellUdpReadARM64LinuxConvert", "ShellUdpReadARM64MacOSConvert",
     "ShellUdpReadARM64WindowsConvert", "ShellUdpReadRISCV64Start", "ShellUdpReadX86_64LinuxConvert",
     "ShellUdpReadX86_64MacOSConvert", "ShellUdpReadX86_64WindowsConvert",),
    ("ShellUdpReadARM64LinuxPoll", "ShellUdpReadARM64MacOSPoll", "ShellUdpReadARM64WindowsPoll",
     "ShellUdpReadRISCV64Held", "ShellUdpReadX86_64LinuxPoll", "ShellUdpReadX86_64MacOSPoll",
     "ShellUdpReadX86_64WindowsPoll",),
    ("ShellUdpReadARM64LinuxWalk", "ShellUdpReadARM64MacOSWalk", "ShellUdpReadARM64WindowsWalk",
     "ShellUdpReadRISCV64Commit", "ShellUdpReadRISCV64Prepare", "ShellUdpReadX86_64LinuxWalk",
     "ShellUdpReadX86_64MacOSWalk", "ShellUdpReadX86_64WindowsWalk",),
    ("ShellUdpReadARM64LinuxEqual", "ShellUdpReadARM64MacOSEqual", "ShellUdpReadARM64WindowsEqual",
     "ShellUdpReadRISCV64Bridge", "ShellUdpReadX86_64LinuxEqual", "ShellUdpReadX86_64MacOSEqual",
     "ShellUdpReadX86_64WindowsEqual",),
    ("ShellUdpReadRISCV64Convert",),
    ("ShellUdpReadRISCV64Attempt",),
    ("ShellUdpReadRISCV64Walk",),
    ("ShellUdpReadRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ShellUdpRead" then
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
    if len(prior) != 7729:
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
        filename = f"ShellUdpRead{isa}Equal"
        platform = next((os for os in ("Linux", "MacOS", "Windows") if isa.endswith(os)), "")
        prefix = f"Libp2p.ShellUdpRead.{isa.removesuffix(platform)}" + ("." + platform if platform else "")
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
    with tempfile.TemporaryDirectory(prefix="shell-udp-read-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
