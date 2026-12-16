#!/usr/bin/env python3
"""Check the rejected message scoring Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/score-rejected")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "cfeb4dd2712b264d055200ae669bb45379607a52"
PRIOR_CANDIDATE = "9e2b51177c1e52ea3516e5aba47852ab4b8c0b7c"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyARM64Steps", "BehaviourPenaltyRISCV64Control", "BehaviourPenaltyRISCV64Decode",
     "BehaviourPenaltyRounding", "BehaviourPenaltyX86_64Steps", "DecayRounding", "HeapFreeMetadata",
     "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique", "IdLessRISCV64Decode",
     "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxFindLayout", "IdxFindRISCV64Decode",
     "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps", "KeepOutboundPlan",
     "KeepOutboundRISCV64Decode", "KeepOutboundReference", "ListOutboundRISCV64Decode",
     "ListOutboundRISCV64Interleavings", "MsPutX86_64Steps", "MuxRstRISCV64Decode",
     "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference",
     "OnStreamCloseX86_64Steps", "PeerConnsRISCV64Decode", "PeerEvictARM64Steps",
     "PeerEvictReference", "PeerEvictX86_64Steps", "PeerOtherX86_64Steps", "PeerReleaseReference",
     "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QStreamOfRISCV64Decode",
     "QStreamOfRISCV64Interleavings", "RISCV64FFlags", "ScoreInvalidARM64Steps",
     "ScoreInvalidRISCV64Decode", "ScoreInvalidReference", "SeenDeliveredRISCV64Decode",
     "SeenDeliveredRISCV64Interleavings", "SeenDeliveredRISCV64Shared", "ShellLayoutReference",),
    ("BehaviourPenaltyARM64Execution", "BehaviourPenaltyRISCV64Fetch", "BehaviourPenaltyRISCV64Jam",
     "BehaviourPenaltyRISCV64Normalize", "BehaviourPenaltyRISCV64PublicTrace",
     "BehaviourPenaltyRISCV64SumNormalize", "BehaviourPenaltyUnits",
     "BehaviourPenaltyX86_64Execution", "DecayARM64Rounding", "DecayX86_64Rounding", "HeapFreeFields",
     "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds",
     "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundCursor", "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch",
     "McSentX86_64Steps", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch",
     "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps",
     "PeerEvictARM64Segments", "PeerEvictX86_64Segments", "QEventRISCV64Fetch",
     "QStreamOfRISCV64Fetch", "ScoreInvalidRISCV64Fetch", "ScoreInvalidRISCV64Unique",
     "ScoreInvalidX86_64Steps", "SeenDeliveredRISCV64Fetch", "SeenFindReference",
     "ShellLayoutARM64Steps",),
    ("BehaviourPenaltyARM64Concurrency", "BehaviourPenaltyARM64Conversion",
     "BehaviourPenaltyARM64Dyadic", "BehaviourPenaltyRISCV64AlignmentMath",
     "BehaviourPenaltyRISCV64CountRound", "BehaviourPenaltyRISCV64Finish",
     "BehaviourPenaltyRISCV64Retire", "BehaviourPenaltyX86_64Concurrency", "DecayX86_64Encoding",
     "HeapFreeWords", "HeapFreeX86_64Effect", "IdLessRISCV64Boundary", "IdxFindAccess",
     "IdxFindRISCV64RAM", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "KeepOutboundWalk",
     "ListOutboundRISCV64Boundary", "ListOutboundRISCV64Steps", "MuxRstRISCV64Steps",
     "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready",
     "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "ScoreInvalidRISCV64Deterministic",
     "ScoreInvalidX86_64Segments", "SeenDeliveredRISCV64Boundary",),
    ("BehaviourPenaltyARM64AddAlignment", "BehaviourPenaltyARM64Sticky",
     "BehaviourPenaltyRISCV64CountPath", "BehaviourPenaltyRISCV64RoundLeaf",
     "BehaviourPenaltyRISCV64Scalar", "BehaviourPenaltyX86_64Conversion", "HeapFreeRISCV64Boundary",
     "HeapFreeX86_64Steps0", "HeapFreeX86_64Steps1", "HeapFreeX86_64Steps2", "IdLessRISCV64Support",
     "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "KeepOutboundSearch", "ListOutboundRISCV64",
     "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame",
     "PeerReleaseARM64Schedule", "QEventRISCV64Support", "QStreamOfRISCV64Support",
     "ScoreInvalidRISCV64Boundary", "SeenDeliveredRISCV64Locality", "SeenFindTransport",),
    ("BehaviourPenaltyARM64Far", "BehaviourPenaltyRISCV64AlignWord",
     "BehaviourPenaltyRISCV64Arithmetic", "BehaviourPenaltyRISCV64Boundary",
     "BehaviourPenaltyRISCV64Registers", "BehaviourPenaltyX86_64AddRound",
     "BehaviourPenaltyX86_64CountState", "HeapFreeX86_64Steps", "IdxFindRISCV64Locality",
     "IdxFindX86_64Traverse", "KeepOutboundLoops", "KeepOutboundRISCV64Boundary",
     "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop",
     "SeenDeliveredRISCV64Path",),
    ("BehaviourPenaltyARM64Add", "BehaviourPenaltyRISCV64AlignPath", "BehaviourPenaltyRISCV64Refine",
     "BehaviourPenaltyRISCV64RoundedPath", "BehaviourPenaltyX86_64AddAlign", "HeapFreeX86_64Segments",
     "IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "KeepOutboundSimulation",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "ScoreInvalidARM64Segments",
     "SeenDeliveredRISCV64Operations",),
    ("BehaviourPenaltyARM64Equal", "BehaviourPenaltyRISCV64Fields",
     "BehaviourPenaltyRISCV64FinitePath", "BehaviourPenaltyRISCV64Schedule",
     "BehaviourPenaltyRISCV64Sort", "BehaviourPenaltyX86_64Add", "IdxFindRISCV64Observations",
     "IdxFindRISCV64Scalar", "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps",
     "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal",),
    ("BehaviourPenaltyRISCV64Entry", "BehaviourPenaltyRISCV64FiniteReference",
     "BehaviourPenaltyRISCV64Invariants", "BehaviourPenaltyX86_64Numeric", "IdxFindRISCV64Ops",
     "KeepOutboundRISCV64Access", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory",
     "PeerEvictX86_64Memory",),
    ("BehaviourPenaltyRISCV64Loads", "BehaviourPenaltyRISCV64Numeric", "BehaviourPenaltyRISCV64Tail",
     "BehaviourPenaltyX86_64Equal", "HeapFreeRISCV64Memory", "KeepOutboundRISCV64Memory",
     "OnStreamCloseRISCV64Return", "PeerEvictX86_64Setup", "ScoreInvalidARM64Absent",
     "ScoreInvalidARM64Disabled", "ScoreInvalidARM64Empty", "ScoreInvalidARM64Found",
     "ScoreInvalidRISCV64Ops", "ScoreInvalidX86_64Absent", "ScoreInvalidX86_64Disabled",
     "ScoreInvalidX86_64Empty", "ScoreInvalidX86_64Found",),
    ("BehaviourPenaltyRISCV64Middle", "HeapFreeRISCV64Ops", "HeapFreeX86_64Memory",
     "KeepOutboundRISCV64BranchOps", "KeepOutboundRISCV64Move", "KeepOutboundRISCV64Spill",
     "OnStreamCloseRISCV64Ops", "ScoreInvalidARM64Equal", "ScoreInvalidRISCV64Recorded",
     "ScoreInvalidX86_64Equal",),
    ("BehaviourPenaltyRISCV64Call", "HeapFreeRISCV64Recorded", "KeepOutboundRISCV64Saved",
     "ScoreInvalidRISCV64Branch",),
    ("BehaviourPenaltyRISCV64Equal", "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar",
     "KeepOutboundRISCV64Data",),
    ("HeapFreeRISCV64Loop", "KeepOutboundRISCV64Restore",),
    ("HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0",
     "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01",
     "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0",
     "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1",
     "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1",
     "KeepOutboundRISCV64Return",),
    ("HeapFreeRISCV64Walk", "KeepOutboundRISCV64Control",),
    ("HeapFreeRISCV64Finish", "KeepOutboundRISCV64Branch",),
    ("HeapFreeRISCV64Safety", "KeepOutboundRISCV64LoopState",),
    ("HeapFreeRISCV64Equal", "KeepOutboundRISCV64CellOps",),
    ("ScoreInvalidRISCV64Finish",),
    ("ScoreInvalidRISCV64Absent", "ScoreInvalidRISCV64Disabled", "ScoreInvalidRISCV64Empty",
     "ScoreInvalidRISCV64Found",),
    ("ScoreInvalidRISCV64Safe",),
    ("ScoreInvalidRISCV64Equal",),
)
EXPECTED = (
    ("Models/BehaviourPenaltyARM64", "Models/BehaviourPenaltyX86_64", "Models/IdxFindRISCV64",
     "Models/MsPutRISCV64", "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64",
     "Models/PeerConnsRISCV64", "Models/PeerReleaseRISCV64", "Models/QStreamOfRISCV64",
     "Models/RISCV64FFlags", "Models/SeenDeliveredRISCV64", "Models/TopicTidyRISCV64",
     "Reference/AppStream", "Reference/BehaviourPenalty", "Reference/Decay", "Reference/Hash",
     "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd", "Reference/KeepOutbound",
     "Reference/McArgs", "Reference/McSent", "Reference/MsPut", "Reference/MuxRst",
     "Reference/PeerOther", "Reference/PeerRelease", "Reference/PeerTopicAt", "Reference/QStreamBind",
     "Reference/SeenArgs", "Reference/SeenDelivered", "Reference/ShellLayout", "Reference/TopicAt",
     "Reference/TopicTidy",),
    ("Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/McSentX86_64",
     "Models/MsPutX86_64", "Models/MuxRstRISCV64RAM", "Models/PeerOtherX86_64",
     "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64", "Models/SeenDeliveredRISCV64Contract",
     "Proofs/TopicTidyRISCV64Decode", "Reference/IdxFind", "Reference/OnStreamClose",
     "Reference/Params", "Reference/PeerEvict", "Reference/QStreamOf", "Reference/StreamReset",
     "Requirements/BehaviourPenaltyARM64", "Requirements/BehaviourPenaltyX86_64",
     "Requirements/HeapFree", "Requirements/IdLessRISCV64",),
    ("Models/BehaviourPenaltyRISCV64Scalar", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64",
     "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/SeenDeliveredRISCV64Schedule",
     "Proofs/TopicTidyRISCV64Steps", "Reference/ScoreInvalid", "Reference/SeenFind",
     "Requirements/BehaviourPenaltyARM64Equal", "Requirements/BehaviourPenaltyX86_64Equal",
     "Requirements/KeepOutboundRISCV64", "Requirements/QStreamOfRISCV64", "Requirements/StreamReset",),
    ("Models/HeapFreeRISCV64", "Models/HeapFreeX86_64", "Models/IdxFindRISCV64Schedule",
     "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/QStreamOfRISCV64Schedule", "Models/ScoreInvalidRISCV64", "Reference/ScoreRejected",
     "Requirements/BehaviourPenaltyRISCV64", "Requirements/KeepOutboundRISCV64Access",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/ScoreInvalid",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Models/ScoreRejectedARM64", "Models/ScoreRejectedRISCV64",
     "Models/ScoreRejectedX86_64", "Requirements/BehaviourPenaltyRISCV64Execution",
     "Requirements/IdxFindX86_64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/ScoreRejected",),
    ("Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/ScoreInvalidARM64",
     "Models/ScoreInvalidX86_64", "Models/StreamResetARM64", "Models/StreamResetX86_64",
     "Requirements/BehaviourPenaltyRISCV64Equal", "Requirements/HeapFreeX86_64Equal",),
    ("Models/ScoreInvalidRISCV64Contract", "Models/StreamResetARM64Contract",
     "Models/StreamResetX86_64Contract", "Requirements/HeapFreeARM64Equal",
     "Requirements/HeapFreeRISCV64Equal",),
    ("Models/ScoreInvalidARM64Contract", "Models/ScoreInvalidX86_64Contract",
     "Requirements/ScoreInvalidRISCV64Equal",),
    ("Models/ScoreRejectedRISCV64Contract", "Requirements/ScoreInvalidARM64Equal",
     "Requirements/ScoreInvalidX86_64Equal",),
    ("Models/ScoreRejectedARM64Contract", "Models/ScoreRejectedX86_64Contract",
     "Requirements/ScoreRejectedRISCV64Equal",),
    ("Requirements/ScoreRejectedARM64Equal", "Requirements/ScoreRejectedX86_64Equal",),
)
SUBMISSION = (
    ("ScoreRejectedARM64Steps", "ScoreRejectedRISCV64CounterAbsent",
     "ScoreRejectedRISCV64CounterDisabled", "ScoreRejectedRISCV64CounterEmpty",
     "ScoreRejectedRISCV64CounterTail", "ScoreRejectedRISCV64Decode", "ScoreRejectedRISCV64Unique",
     "ScoreRejectedX86_64Effects",),
    ("ScoreRejectedARM64Segments", "ScoreRejectedRISCV64CounterCall",
     "ScoreRejectedRISCV64CounterSkip", "ScoreRejectedRISCV64Fetch", "ScoreRejectedX86_64Count",
     "ScoreRejectedX86_64Inner", "ScoreRejectedX86_64Outer",),
    ("ScoreRejectedARM64Memory", "ScoreRejectedRISCV64Counter", "ScoreRejectedX86_64Steps",),
    ("ScoreRejectedARM64Begin", "ScoreRejectedARM64Read", "ScoreRejectedRISCV64Boundary",
     "ScoreRejectedX86_64Segments",),
    ("ScoreRejectedARM64Again", "ScoreRejectedARM64Called", "ScoreRejectedARM64Restore",
     "ScoreRejectedARM64Resume", "ScoreRejectedARM64Start", "ScoreRejectedARM64Unique",
     "ScoreRejectedRISCV64Memory", "ScoreRejectedX86_64Memory",),
    ("ScoreRejectedARM64Loop", "ScoreRejectedRISCV64Ops", "ScoreRejectedX86_64Begin",
     "ScoreRejectedX86_64Read", "ScoreRejectedX86_64Restore",),
    ("ScoreRejectedARM64Equal", "ScoreRejectedRISCV64Recorded", "ScoreRejectedX86_64Again",
     "ScoreRejectedX86_64Called", "ScoreRejectedX86_64Resume", "ScoreRejectedX86_64Start",
     "ScoreRejectedX86_64Unique",),
    ("ScoreRejectedRISCV64Frame", "ScoreRejectedX86_64Loop",),
    ("ScoreRejectedRISCV64Control", "ScoreRejectedRISCV64Delta", "ScoreRejectedRISCV64Start",
     "ScoreRejectedX86_64Equal",),
    ("ScoreRejectedRISCV64Read", "ScoreRejectedRISCV64Restore", "ScoreRejectedRISCV64Transfer",),
    ("ScoreRejectedRISCV64Again", "ScoreRejectedRISCV64Init", "ScoreRejectedRISCV64Test",),
    ("ScoreRejectedRISCV64Called",),
    ("ScoreRejectedRISCV64Resume",),
    ("ScoreRejectedRISCV64Safety",),
    ("ScoreRejectedRISCV64Loop",),
    ("ScoreRejectedRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+X86.Effects", "+X86.Theorems", "+X86.SoftFloat", "+Arm64.Trusted.ISA.Float",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ScoreRejected" then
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
    if len(prior) != 4781:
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
        filename = f"ScoreRejected{isa}Equal"
        prefix = f"Libp2p.ScoreRejected.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="score-rejected-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
