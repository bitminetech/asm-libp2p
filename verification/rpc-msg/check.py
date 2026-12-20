#!/usr/bin/env python3
"""Check the Gossipsub message handling Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/rpc-msg")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "8fd7a061af8254049f4276ad7672dfff5dbecd4d"
PRIOR_CANDIDATE = "4f19b6b481f38b61d121d6f06b863fd93debdd6e"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyARM64Steps", "BehaviourPenaltyRISCV64Control", "BehaviourPenaltyRISCV64Decode",
     "BehaviourPenaltyRounding", "BehaviourPenaltyX86_64Steps", "CheckAddrRISCV64Decode",
     "DecayRounding", "GSAllocRISCV64Decode", "GSAllocReference", "GSPushFields",
     "GSPushRISCV64Decode", "GSRpcRISCV64Decode", "GSSendSubRISCV64Decode",
     "GossipOutReadyRISCV64Decode", "HashARM64Steps", "HashRISCV64Decode", "HashRISCV64Interleavings",
     "HashX86_64Steps", "HeapAllocARM64Steps", "HeapAllocRISCV64Decode", "HeapAllocReference",
     "HeapFreeMetadata", "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique", "IdLessRISCV64Decode",
     "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxFindLayout", "IdxFindRISCV64Decode",
     "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps", "KeepOutboundPlan",
     "KeepOutboundRISCV64Decode", "KeepOutboundReference", "ListOutboundRISCV64Decode",
     "ListOutboundRISCV64Interleavings", "MeshRemoveRISCV64Steps", "MsPutRISCV64Decode",
     "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps", "MuxRstRISCV64Decode",
     "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference",
     "OnStreamCloseX86_64Steps", "PbNextRISCV64Decode", "PbNextReference", "PeerConnsRISCV64Decode",
     "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps", "PeerReleaseReference",
     "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QFinRISCV64Decode",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "RandomBlockReference", "ScoreInvalidARM64Steps", "ScoreInvalidRISCV64Decode",
     "ScoreInvalidReference", "ShellLayoutReference", "ShuffleOrder", "StreamAppendARM64Steps",
     "StreamFreeRISCV64Decode", "StreamFreeRISCV64Timing", "StreamFreeReference",
     "StreamResetRISCV64Decode", "TopicFindRISCV64Decode", "TopicFindRISCV64Interleavings",
     "TopicFindReference", "TopicFindX86_64Steps",),
    ("BehaviourPenaltyARM64Execution", "BehaviourPenaltyRISCV64Fetch", "BehaviourPenaltyRISCV64Jam",
     "BehaviourPenaltyRISCV64Normalize", "BehaviourPenaltyRISCV64PublicTrace",
     "BehaviourPenaltyRISCV64SumNormalize", "BehaviourPenaltyUnits",
     "BehaviourPenaltyX86_64Execution", "CheckAddrRISCV64Fetch", "DecayARM64Rounding",
     "DecayX86_64Rounding", "FieldBytesReference", "GSAllocRISCV64Fetch", "GSAllocRISCV64Unique",
     "GSPushRISCV64Fetch", "GSPushRISCV64Unique", "GSRpcRISCV64Fetch", "GSSendSubRISCV64Fetch",
     "GossipOutReadyRISCV64Fetch", "HashARM64", "HashARM64Concurrency", "HashRISCV64Fetch",
     "HashX86_64", "HashX86_64Concurrency", "HeapAllocARM64Segments", "HeapAllocRISCV64Fetch",
     "HeapAllocRISCV64Unique", "HeapAllocX86_64Effects", "HeapFreeFields", "HeapFreeRISCV64Fetch",
     "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds", "IdxFindRISCV64Fetch",
     "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments", "KeepOutboundCursor",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "MeshRemoveRISCV64Fetch",
     "MsPutRISCV64Fetch", "MsPutRISCV64Steps", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch",
     "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments", "PbNextRISCV64Fetch",
     "PbNextX86_64Steps", "PeerConnsRISCV64Steps", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch",
     "RandomBlockPack", "ScoreInvalidRISCV64Fetch", "ScoreInvalidRISCV64Unique",
     "ScoreInvalidX86_64Steps", "SeenFindReference", "ShellLayoutARM64Steps",
     "StreamFreeRISCV64Fetch", "StreamResetRISCV64Fetch", "StreamResetRISCV64Unique",
     "TopicFindBounds", "TopicFindRISCV64Fetch", "TopicFindRISCV64Steps", "TopicFindX86_64Locality",
     "TopicFindX86_64Segments",),
    ("BehaviourPenaltyARM64Concurrency", "BehaviourPenaltyARM64Conversion",
     "BehaviourPenaltyARM64Dyadic", "BehaviourPenaltyRISCV64AlignmentMath",
     "BehaviourPenaltyRISCV64CountRound", "BehaviourPenaltyRISCV64Finish",
     "BehaviourPenaltyRISCV64Retire", "BehaviourPenaltyX86_64Concurrency", "CheckAddrRISCV64Steps",
     "CtlPruneReference", "DecayX86_64Encoding", "HashARM64Equal", "HashRISCV64Boundary",
     "HashX86_64Equal", "HeapAllocX86_64Part0", "HeapAllocX86_64Part1", "HeapAllocX86_64Part2",
     "HeapFreeWords", "IdLessRISCV64Boundary", "IdxFindARM64Steps", "IdxFindAccess",
     "IdxFindRISCV64RAM", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "KeepOutboundWalk",
     "ListOutboundRISCV64Boundary", "ListOutboundRISCV64Steps", "MsPutRISCV64RAM",
     "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps",
     "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready", "PbNextX86_64Segments",
     "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "RandomBlockMaterial",
     "ScoreInvalidRISCV64Deterministic", "ScoreInvalidX86_64Segments", "TopicFindARM64Steps",
     "TopicFindAccess", "TopicFindRISCV64RAM", "TopicFindX86_64Loop", "TopicFindX86_64Schedule",),
    ("BehaviourPenaltyARM64AddAlignment", "BehaviourPenaltyARM64Sticky",
     "BehaviourPenaltyRISCV64CountPath", "BehaviourPenaltyRISCV64RoundLeaf",
     "BehaviourPenaltyRISCV64Scalar", "BehaviourPenaltyX86_64Conversion", "CtlPruneGeometry",
     "GSAllocRISCV64Boundary", "GSAllocWords", "GSPushRISCV64Boundary", "GSRpcRISCV64Boundary",
     "GSSendSubRISCV64Boundary", "GossipOutReadyRISCV64Boundary", "HashRISCV64Support",
     "HeapAllocRISCV64Boundary", "HeapAllocWords", "HeapAllocX86_64Steps", "HeapFreeRISCV64Boundary",
     "IdLessRISCV64Support", "IdxFindARM64Frame", "IdxFindARM64Schedule", "IdxFindRISCV64Boundary",
     "IdxFindX86_64Bytes", "KeepOutboundSearch", "ListOutboundRISCV64", "MsPutRISCV64Boundary",
     "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary", "PbNextARM64Steps",
     "PbNextRISCV64Boundary", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QFinRISCV64Boundary", "QStreamOfRISCV64Support", "RandomBlockGeometry",
     "ScoreInvalidRISCV64Boundary", "SeenFindTransport", "StreamFreeRISCV64Boundary",
     "StreamResetFields", "StreamResetRISCV64Boundary", "TopicFindARM64Frame",
     "TopicFindARM64Schedule", "TopicFindRISCV64Boundary", "TopicFindX86_64Bytes",),
    ("BehaviourPenaltyARM64Far", "BehaviourPenaltyRISCV64AlignWord",
     "BehaviourPenaltyRISCV64Arithmetic", "BehaviourPenaltyRISCV64Boundary",
     "BehaviourPenaltyRISCV64Registers", "BehaviourPenaltyX86_64AddRound",
     "BehaviourPenaltyX86_64CountState", "CtlPruneBuffers", "GSAllocRISCV64Safe", "GSRpcWords",
     "HashRISCV64", "HeapAllocRISCV64Safe", "HeapAllocX86_64Segments", "IdLessRISCV64",
     "IdxFindARM64Loop", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse", "KeepOutboundLoops",
     "KeepOutboundRISCV64Boundary", "MsPutRISCV64Locality", "OnStreamCloseARM64Ready",
     "OnStreamCloseRISCV64Locality", "PbNextARM64Segments", "PeerReleaseARM64Loop",
     "RandomBlockBounds", "StreamResetView", "TopicFindARM64Loop", "TopicFindRISCV64Locality",
     "TopicFindX86_64Traverse",),
    ("BehaviourPenaltyARM64Add", "BehaviourPenaltyRISCV64AlignPath", "BehaviourPenaltyRISCV64Refine",
     "BehaviourPenaltyRISCV64RoundedPath", "BehaviourPenaltyX86_64AddAlign", "CtlPruneAddress",
     "GSRpcEdits", "GSRpcLimits", "HashRISCV64Equal", "IdxFindARM64Bytes", "IdxFindRISCV64Path",
     "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "KeepOutboundSimulation", "MsPutRISCV64Path",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "RandomBlockLocals",
     "ScoreInvalidARM64Segments", "StreamResetTrailer", "TopicFindARM64Bytes", "TopicFindRISCV64Path",
     "TopicFindX86_64Call",),
    ("BehaviourPenaltyARM64Equal", "BehaviourPenaltyRISCV64Fields",
     "BehaviourPenaltyRISCV64FinitePath", "BehaviourPenaltyRISCV64Schedule",
     "BehaviourPenaltyRISCV64Sort", "BehaviourPenaltyX86_64Add", "GSSendExtWords", "GSSendSubWords",
     "IdxFindARM64Traverse", "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar",
     "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsPutRISCV64Observations",
     "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar",
     "PeerReleaseARM64Equal", "RandomBelowGeometry", "TopicFindARM64Traverse",
     "TopicFindRISCV64Observations", "TopicFindRISCV64Scalar", "TopicFindX86_64Equal",),
    ("BehaviourPenaltyRISCV64Entry", "BehaviourPenaltyRISCV64FiniteReference",
     "BehaviourPenaltyRISCV64Invariants", "BehaviourPenaltyX86_64Numeric", "GSSendSubSpan",
     "GossipOutReadyReference", "IdxFindARM64Call", "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access",
     "MsPutRISCV64Branches", "MsPutRISCV64Ops", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory",
     "PeerEvictX86_64Memory", "RandomBelowFrame", "TopicFindARM64Call", "TopicFindRISCV64Ops",),
    ("BehaviourPenaltyRISCV64Loads", "BehaviourPenaltyRISCV64Numeric", "BehaviourPenaltyRISCV64Tail",
     "BehaviourPenaltyX86_64Equal", "GSAllocRISCV64Memory", "GSPushRISCV64Memory",
     "GSRpcRISCV64Memory", "GSSendSubRISCV64Memory", "GossipOutReadyRISCV64Memory",
     "HeapAllocARM64Memory", "HeapAllocRISCV64Memory", "HeapFreeRISCV64Memory", "IdxFindARM64Equal",
     "KeepOutboundRISCV64Memory", "MsPutRISCV64Store", "OnStreamCloseRISCV64Return",
     "PbNextARM64Memory", "PbNextRISCV64Memory", "PbNextX86_64Memory", "PeerEvictARM64Setup",
     "PeerEvictX86_64Setup", "QFinRISCV64Ops", "ScoreInvalidARM64Absent", "ScoreInvalidARM64Disabled",
     "ScoreInvalidARM64Empty", "ScoreInvalidARM64Found", "ScoreInvalidRISCV64Ops",
     "ScoreInvalidX86_64Absent", "ScoreInvalidX86_64Disabled", "ScoreInvalidX86_64Empty",
     "ScoreInvalidX86_64Found", "ScoreRejectedRISCV64CounterTail", "ShuffleGeometry",
     "StreamFreeRISCV64Memory", "StreamResetRISCV64Memory", "TopicFindARM64Equal",
     "TopicFindRISCV64Store",),
    ("BehaviourPenaltyRISCV64Middle", "GSAllocRISCV64Ops", "GSPushRISCV64Ops", "GSRpcRISCV64Ops",
     "GSSendSubRISCV64Ops", "GossipOutReadyRISCV64Ops", "HeapAllocARM64Back", "HeapAllocARM64Safe",
     "HeapAllocRISCV64Ops", "HeapAllocX86_64Memory", "HeapFreeRISCV64Ops",
     "KeepOutboundRISCV64BranchOps", "KeepOutboundRISCV64Move", "KeepOutboundRISCV64Spill",
     "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops", "PbNextARM64Invariant", "PbNextRISCV64Ops",
     "PbNextX86_64Invariant", "PeerEvictARM64Unique", "PeerEvictARM64Visit", "ScoreInvalidARM64Equal",
     "ScoreInvalidRISCV64Recorded", "ScoreInvalidX86_64Equal", "StreamFreeRISCV64Ops",
     "StreamResetRISCV64Ops", "TopicFindRISCV64Return",),
    ("BehaviourPenaltyRISCV64Call", "GSAllocRISCV64Recorded", "GSPushRISCV64Recorded",
     "GSRpcRISCV64Recorded", "GSSendSubRISCV64Recorded", "GossipOutReadyRISCV64Recorded",
     "HeapAllocARM64Advance", "HeapAllocARM64Exhausted", "HeapAllocARM64Finish", "HeapAllocARM64Grow",
     "HeapAllocARM64Ready", "HeapAllocARM64Split", "HeapAllocARM64Start", "HeapAllocARM64Take",
     "HeapAllocARM64TakeNext", "HeapAllocARM64Toolarge", "HeapAllocRISCV64Recorded",
     "HeapAllocX86_64Back", "HeapAllocX86_64Safe", "HeapFreeRISCV64Recorded",
     "KeepOutboundRISCV64Saved", "MsPutRISCV64Loop", "PbNextARM64Advance", "PbNextARM64Enter",
     "PbNextARM64Exit", "PbNextARM64FixedLast", "PbNextARM64FixedMore", "PbNextARM64Integer",
     "PbNextARM64Narrow", "PbNextARM64NarrowShort", "PbNextARM64NoInput", "PbNextARM64Overflow",
     "PbNextARM64Oversize", "PbNextARM64Short", "PbNextARM64Slice", "PbNextARM64Start",
     "PbNextARM64Tenth", "PbNextARM64Terminal", "PbNextARM64Unknown", "PbNextARM64Wide",
     "PbNextARM64WideShort", "PbNextARM64WireBytes", "PbNextARM64WireZero", "PbNextARM64Zero",
     "PbNextRISCV64Recorded", "PbNextX86_64Advance", "PbNextX86_64Enter", "PbNextX86_64Exit",
     "PbNextX86_64FixedLast", "PbNextX86_64FixedMore", "PbNextX86_64Integer", "PbNextX86_64Narrow",
     "PbNextX86_64NarrowShort", "PbNextX86_64NoInput", "PbNextX86_64Overflow", "PbNextX86_64Oversize",
     "PbNextX86_64Short", "PbNextX86_64Slice", "PbNextX86_64Start", "PbNextX86_64Tenth",
     "PbNextX86_64Terminal", "PbNextX86_64Unknown", "PbNextX86_64Wide", "PbNextX86_64WideShort",
     "PbNextX86_64WireBytes", "PbNextX86_64WireZero", "PbNextX86_64Zero", "PeerEvictARM64Dispatch",
     "ScoreInvalidRISCV64Branch", "ScoreRejectedRISCV64CounterCall", "StreamFreeRISCV64Recorded",
     "StreamResetRISCV64Recorded", "TopicFindRISCV64Setup",),
    ("BehaviourPenaltyRISCV64Equal", "GSAllocRISCV64Branch", "HeapAllocARM64Equal",
     "HeapAllocRISCV64Branch", "HeapAllocX86_64Advance", "HeapAllocX86_64Exhausted",
     "HeapAllocX86_64Finish", "HeapAllocX86_64Grow", "HeapAllocX86_64Ready", "HeapAllocX86_64Split",
     "HeapAllocX86_64Start", "HeapAllocX86_64Take", "HeapAllocX86_64TakeNext",
     "HeapAllocX86_64Toolarge", "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar",
     "KeepOutboundRISCV64Data", "MsPutRISCV64Setup", "PbNextARM64Execution", "PbNextRISCV64Delta",
     "PbNextX86_64Execution", "PeerEvictARM64Call", "StreamFreeRISCV64Delta",
     "StreamResetRISCV64Branch", "TopicFindRISCV64Iteration",),
    ("HeapAllocX86_64Equal", "HeapFreeRISCV64Loop", "KeepOutboundRISCV64Restore", "MsPutRISCV64Call",
     "PbNextARM64Equal", "PbNextX86_64Equal", "PeerEvictARM64Finish", "TopicFindRISCV64Loop",),
    ("HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0",
     "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01",
     "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0",
     "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1",
     "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1",
     "KeepOutboundRISCV64Return", "MsPutRISCV64Equal", "PeerEvictARM64Safety", "TopicFindRISCV64Call",),
    ("GSAllocRISCV64Ready", "HeapAllocRISCV64Ready", "HeapFreeRISCV64Walk",
     "KeepOutboundRISCV64Control", "PeerEvictARM64Equal", "TopicFindRISCV64Equal",),
    ("GSAllocRISCV64Control", "HeapAllocRISCV64Control", "HeapFreeRISCV64Finish",
     "KeepOutboundRISCV64Branch",),
    ("GSAllocRISCV64Frame", "HeapAllocRISCV64Frame", "HeapFreeRISCV64Safety",
     "KeepOutboundRISCV64LoopState",),
    ("GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow",
     "GSAllocRISCV64Init", "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split",
     "GSAllocRISCV64Start", "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "HeapAllocRISCV64Advance",
     "HeapAllocRISCV64Exhausted", "HeapAllocRISCV64Finish", "HeapAllocRISCV64Grow",
     "HeapAllocRISCV64Large", "HeapAllocRISCV64Select", "HeapAllocRISCV64Split",
     "HeapAllocRISCV64Start", "HeapAllocRISCV64Take", "HeapAllocRISCV64TakeNext",
     "HeapFreeRISCV64Equal", "KeepOutboundRISCV64CellOps",),
    ("GSAllocRISCV64Equal", "GSPushRISCV64Frame", "HeapAllocRISCV64Equal",
     "ScoreInvalidRISCV64Finish", "StreamResetRISCV64Frame",),
    ("GSPushRISCV64Finish", "GSPushRISCV64Transfer", "GSRpcRISCV64Frame", "GSRpcRISCV64Unique",
     "ScoreInvalidRISCV64Absent", "ScoreInvalidRISCV64Disabled", "ScoreInvalidRISCV64Empty",
     "ScoreInvalidRISCV64Found", "StreamResetRISCV64Setup",),
    ("GSPushRISCV64Nested", "GSRpcRISCV64Control", "GSRpcRISCV64Delta", "GSRpcRISCV64Transfer",
     "ScoreInvalidRISCV64Safe", "ScoreRejectedRISCV64CounterAbsent",
     "ScoreRejectedRISCV64CounterDisabled", "ScoreRejectedRISCV64CounterEmpty",
     "StreamResetRISCV64Transfer",),
    ("GSPushRISCV64Control", "GSRpcRISCV64Byte", "GSRpcRISCV64Spills", "ScoreInvalidRISCV64Equal",
     "StreamResetRISCV64Test",),
    ("GSPushRISCV64Read", "GSRpcRISCV64Nested", "GSRpcRISCV64Read", "GSRpcRISCV64Shifts",
     "ScoreRejectedRISCV64CounterSkip", "StreamResetRISCV64Enter", "StreamResetRISCV64Finish",),
    ("GSPushRISCV64Tag", "GSRpcRISCV64Held", "ScoreRejectedRISCV64Counter",
     "StreamResetRISCV64Nested", "StreamResetRISCV64Trailer",),
    ("GSPushRISCV64Peer", "GSRpcRISCV64Check", "GSRpcRISCV64Finish", "GSRpcRISCV64Inner",
     "GSRpcRISCV64Key", "GSRpcRISCV64Lengths", "GSRpcRISCV64Outer", "GSRpcRISCV64Reserve",
     "GSRpcRISCV64Start", "MeshRemoveRISCV64Boundary", "StreamResetRISCV64Call",
     "StreamResetRISCV64Exit",),
    ("GSPushRISCV64Size", "GSRpcRISCV64Before", "GSRpcRISCV64Emit", "StreamResetRISCV64Equal",),
    ("GSPushRISCV64Gates", "GSRpcRISCV64Phase", "StreamFreeRISCV64Frame",),
    ("GSPushRISCV64Chunk", "GSPushRISCV64Release", "GSRpcRISCV64Safety", "StreamFreeRISCV64Control",
     "StreamFreeRISCV64Stack",),
    ("GSPushRISCV64Attach", "GSRpcRISCV64Equal", "StreamFreeRISCV64Transfer",),
    ("GSPushRISCV64Call", "StreamFreeRISCV64Start",),
    ("GSPushRISCV64Safety", "StreamFreeRISCV64Calls",),
    ("GSPushRISCV64Equal",),
    ("GSSendSubRISCV64Frame", "GSSendSubRISCV64Unique",),
    ("GSSendSubRISCV64Control", "GSSendSubRISCV64Delta",),
    ("GSSendSubRISCV64Byte", "GSSendSubRISCV64Spills", "GSSendSubRISCV64Transfer",
     "GossipOutReadyRISCV64Delta",),
    ("GSSendSubRISCV64Nested", "GSSendSubRISCV64Shifts",),
    ("GSSendSubRISCV64Congruence",),
    ("GSSendSubRISCV64Held",),
    ("GSSendSubRISCV64ByteRead", "GSSendSubRISCV64Finish", "GSSendSubRISCV64Inner",
     "GSSendSubRISCV64Outer", "GSSendSubRISCV64Resume", "GSSendSubRISCV64Start",),
    ("GSSendSubRISCV64Check", "GSSendSubRISCV64Emit", "GSSendSubRISCV64Lengths",),
    ("GSSendSubRISCV64Before", "GSSendSubRISCV64Fill", "GSSendSubRISCV64Read",),
    ("GSSendSubRISCV64Bound", "GSSendSubRISCV64Write",),
    ("GSSendSubRISCV64Copy", "GSSendSubRISCV64Safety",),
    ("GSSendSubRISCV64CopyRun",),
    ("GSSendSubRISCV64Options",),
    ("GSSendSubRISCV64Queue",),
    ("GSSendSubRISCV64Send",),
    ("GSSendSubRISCV64Body",),
    ("GSSendSubRISCV64Equal",),
    ("GossipOutReadyRISCV64Frame",),
    ("GossipOutReadyRISCV64Control", "GossipOutReadyRISCV64Saved",),
    ("GossipOutReadyRISCV64Transfer",),
    ("GossipOutReadyRISCV64Flags",),
    ("StreamFreeRISCV64Branch",),
    ("StreamFreeRISCV64Gossip", "StreamFreeRISCV64Next", "StreamFreeRISCV64Owner",
     "StreamFreeRISCV64Retire", "StreamFreeRISCV64Return",),
    ("StreamFreeRISCV64Complete",),
    ("StreamFreeRISCV64Bound",),
    ("StreamFreeRISCV64Equal",),
    ("PbNextRISCV64Frame",),
    ("PbNextRISCV64Control",),
    ("PbNextRISCV64Invariant",),
    ("PbNextRISCV64Advance", "PbNextRISCV64Enter", "PbNextRISCV64Exit", "PbNextRISCV64FixedLast",
     "PbNextRISCV64FixedMore", "PbNextRISCV64Integer", "PbNextRISCV64Narrow",
     "PbNextRISCV64NarrowShort", "PbNextRISCV64NoInput", "PbNextRISCV64Overflow",
     "PbNextRISCV64Oversize", "PbNextRISCV64Short", "PbNextRISCV64Slice", "PbNextRISCV64Start",
     "PbNextRISCV64Tenth", "PbNextRISCV64Terminal", "PbNextRISCV64Trace", "PbNextRISCV64Unknown",
     "PbNextRISCV64Wide", "PbNextRISCV64WideShort", "PbNextRISCV64WireBytes", "PbNextRISCV64WireZero",
     "PbNextRISCV64Zero",),
    ("PbNextRISCV64Execution",),
    ("PbNextRISCV64Equal",),
)
EXPECTED = (
    ("Models/BehaviourPenaltyARM64", "Models/BehaviourPenaltyX86_64", "Models/CheckAddrRISCV64",
     "Models/DecayImage", "Models/HandleX86_64", "Models/HashRISCV64", "Models/IdxFindRISCV64",
     "Models/MplexHeaderX86_64", "Models/MsPutRISCV64", "Models/MuxRstRISCV64",
     "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64", "Models/PeerReleaseRISCV64",
     "Models/QStreamOfRISCV64", "Models/RISCV64FFlags", "Models/TopicFindRISCV64",
     "Models/TopicTidyRISCV64", "Models/VarintGetX86_64", "Models/VarintPutARM64",
     "Proofs/VarintPutRISCV64Concurrency", "Reference/AllocSlot", "Reference/AppStream",
     "Reference/BehaviourPenalty", "Reference/CheckAddr", "Reference/Copy", "Reference/Decay",
     "Reference/GsReady", "Reference/Hash", "Reference/HeapFree", "Reference/IdLess",
     "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs", "Reference/MplexHeader",
     "Reference/MsPut", "Reference/MuxRst", "Reference/PBSize", "Reference/PartialFlags",
     "Reference/PeerRelease", "Reference/PeerTopicAt", "Reference/QStreamBind",
     "Reference/RandomBlock", "Reference/RpcMsgTypes", "Reference/SeenArgs",
     "Reference/SeenDelivered", "Reference/ShellEvent", "Reference/ShellLayout",
     "Reference/StreamAppend", "Reference/StreamIndex", "Reference/TopicAt", "Reference/TopicTidy",
     "Reference/VarintGet",),
    ("Models/BehaviourPenaltyRISCV64", "Models/Copy", "Models/DecayRISCV64", "Models/HashARM64",
     "Models/HashX86_64", "Models/IdxAddARM64", "Models/MplexHeaderARM64", "Models/MsPutX86_64",
     "Models/MuxRstRISCV64RAM", "Models/PartialFlagsARM64", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/RandomBlockPack", "Models/SeenDeliveredARM64",
     "Models/StreamAppendARM64", "Models/TopicAtARM64", "Models/VarintGet",
     "Proofs/HandleX86_64Steps", "Proofs/MplexHeader", "Proofs/MplexHeaderRISCV64Concurrency",
     "Proofs/TopicTidyRISCV64Decode", "Proofs/VarintGetReference", "Reference/GSAlloc",
     "Reference/GSPush", "Reference/HeapAlloc", "Reference/IdxFind", "Reference/OnStreamClose",
     "Reference/Params", "Reference/PbNext", "Reference/PeerEvict", "Reference/QStreamOf",
     "Reference/RandomBelow", "Reference/StreamRemoteFin", "Reference/StreamReset",
     "Reference/TopicFind", "Reference/WantsPartial", "Requirements/BehaviourPenaltyARM64",
     "Requirements/BehaviourPenaltyX86_64", "Requirements/HashRISCV64", "Requirements/HeapFree",
     "Requirements/IdLessRISCV64",),
    ("Models/BehaviourPenaltyRISCV64Scalar", "Models/CopyARM64", "Models/DecayRISCV64Scalar",
     "Models/HashRISCV64Schedule", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxFindARM64", "Models/IdxFindRISCV64Contract",
     "Models/IdxFindX86_64", "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PbNextARM64", "Models/PbNextX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseRISCV64Contract", "Models/PeerReleaseX86_64Contract",
     "Models/RandomBlockMaterial", "Models/SeenDeliveredARM64Contract", "Models/TopicFindARM64",
     "Models/TopicFindRISCV64Contract", "Models/TopicFindX86_64", "Models/WantsPartialARM64",
     "Proofs/Copy", "Proofs/MplexHeaderRISCV64Execution", "Proofs/TopicTidyRISCV64Steps",
     "Proofs/VarintGetLoop", "Reference/FieldBytes", "Reference/QFin", "Reference/ScoreInvalid",
     "Reference/ScoreMeshLeave", "Reference/SeenFind", "Reference/Shuffle", "Reference/StreamFree",
     "Requirements/BehaviourPenaltyARM64Equal", "Requirements/BehaviourPenaltyX86_64Equal",
     "Requirements/GSAlloc", "Requirements/GSPush", "Requirements/HashARM64",
     "Requirements/HashX86_64", "Requirements/HeapAlloc", "Requirements/KeepOutboundRISCV64",
     "Requirements/MuxRstRISCV64", "Requirements/PbNext", "Requirements/QStreamOfRISCV64",
     "Requirements/StreamRemoteFin", "Requirements/StreamReset", "Requirements/TopicAtARM64",),
    ("Models/GSAllocRISCV64", "Models/GSPushRISCV64", "Models/HeapAllocRISCV64",
     "Models/HeapFreeRISCV64", "Models/HeapFreeX86_64", "Models/IdxFindARM64Contract",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PartialFlagsARM64Contract",
     "Models/PbNextRISCV64", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/QFinNotifyRISCV64", "Models/QFinRISCV64", "Models/QStreamOfRISCV64Schedule",
     "Models/RandomBlockGeometry", "Models/RpcMsgRISCV64", "Models/ScoreInvalidRISCV64",
     "Models/ScoreMeshLeaveRISCV64", "Models/StreamFreeRISCV64", "Models/StreamResetRISCV64",
     "Models/TopicFindARM64Contract", "Models/TopicFindRISCV64Schedule",
     "Models/TopicFindX86_64Contract", "Proofs/CopyARM64Steps", "Proofs/VarintGetX86_64",
     "Reference/MeshRemove", "Reference/PBVarint", "Reference/RpcMsg",
     "Requirements/BehaviourPenaltyRISCV64", "Requirements/DecayRISCV64", "Requirements/FieldBytes",
     "Requirements/HashARM64Equal", "Requirements/HashRISCV64Equal", "Requirements/HashX86_64Equal",
     "Requirements/KeepOutboundRISCV64Access", "Requirements/MplexHeaderRISCV64Equal",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/QFinNotify", "Requirements/ScoreInvalid", "Requirements/ScoreMeshLeave",
     "Requirements/StreamFree", "Requirements/TopicAtARM64Equal",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/MeshRemoveRISCV64", "Models/PbNextARM64Contract",
     "Models/PbNextX86_64Contract", "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/RandomBlockBounds", "Proofs/VarintGetX86_64Replay", "Reference/CtlPrune",
     "Reference/PBHead", "Requirements/BehaviourPenaltyRISCV64Execution",
     "Requirements/DecayRISCV64Equal", "Requirements/IdxFindARM64Equal",
     "Requirements/IdxFindX86_64Equal", "Requirements/MeshRemove", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/PartialFlagsARM64Equal",
     "Requirements/QFin", "Requirements/RpcMsg", "Requirements/TopicFindARM64Equal",
     "Requirements/TopicFindRISCV64Equal", "Requirements/TopicFindX86_64Equal",),
    ("Models/HeapAllocARM64", "Models/HeapAllocX86_64", "Models/HeapFreeARM64Path",
     "Models/HeapFreeRISCV64Path", "Models/PbNextRISCV64Contract", "Models/RandomBelowGeometry",
     "Models/RpcMsgARM64", "Models/RpcMsgCursor", "Models/RpcMsgX86_64", "Models/ScoreInvalidARM64",
     "Models/ScoreInvalidX86_64", "Models/ScoreMeshLeaveARM64", "Models/ScoreMeshLeaveX86_64",
     "Models/StreamResetARM64", "Models/StreamResetX86_64", "Proofs/VarintGetX86_64Terminal",
     "Reference/GSRpc", "Requirements/BehaviourPenaltyRISCV64Equal", "Requirements/CtlPrune",
     "Requirements/HeapFreeX86_64Equal", "Requirements/PbNextARM64Equal",
     "Requirements/PbNextX86_64Equal", "Requirements/PeerEvictARM64Equal",
     "Requirements/WantsPartialARM64",),
    ("Models/GSAllocRISCV64Contract", "Models/GSPushRISCV64Contract", "Models/GSRpcRISCV64",
     "Models/HeapAllocRISCV64Contract", "Models/QFinNotifyRISCV64Contract",
     "Models/RandomBelowBounds", "Models/RpcMsgARM64Contract", "Models/ScoreInvalidRISCV64Contract",
     "Models/ShuffleGeometry", "Models/StreamResetARM64Contract", "Models/StreamResetRISCV64Contract",
     "Models/StreamResetX86_64Contract", "Proofs/VarintGetX86_64Payload", "Reference/GSSendExt",
     "Reference/GSSendSub", "Requirements/GSRpc", "Requirements/HeapFreeARM64Equal",
     "Requirements/HeapFreeRISCV64Equal", "Requirements/PbNextRISCV64Equal",
     "Requirements/StreamAppendARM64",),
    ("Models/GSRpcRISCV64Contract", "Models/GSSendExtRISCV64", "Models/GSSendSubRISCV64",
     "Models/HeapAllocARM64Contract", "Models/HeapAllocX86_64Contract", "Models/QFinRISCV64Contract",
     "Models/RpcMsgX86_64Contract", "Models/ScoreInvalidARM64Contract",
     "Models/ScoreInvalidX86_64Contract", "Models/ScoreMeshLeaveARM64Contract",
     "Models/ScoreMeshLeaveX86_64Contract", "Reference/GossipOutReady",
     "Requirements/GSAllocRISCV64Equal", "Requirements/GSPushRISCV64Equal", "Requirements/GSSendExt",
     "Requirements/GSSendSub", "Requirements/HeapAllocRISCV64Equal",
     "Requirements/ScoreInvalidRISCV64Equal", "Requirements/StreamResetRISCV64Equal",),
    ("Models/GSSendExtRISCV64Contract", "Models/GSSendSubRISCV64Contract",
     "Models/GossipOutReadyRISCV64", "Models/ScoreMeshLeaveRISCV64Contract",
     "Models/StreamFreeRISCV64Contract", "Requirements/GSRpcRISCV64Equal",
     "Requirements/GossipOutReady", "Requirements/HeapAllocARM64Equal",
     "Requirements/HeapAllocX86_64Equal", "Requirements/ScoreInvalidARM64Equal",
     "Requirements/ScoreInvalidX86_64Equal",),
    ("Models/RpcMsgARM64Entry", "Models/RpcMsgX86_64Entry", "Requirements/GSSendExtRISCV64Equal",
     "Requirements/GSSendSubRISCV64Equal", "Requirements/ScoreMeshLeaveRISCV64Equal",
     "Requirements/StreamFreeRISCV64Equal",),
    ("Models/GossipOutReadyRISCV64Contract", "Models/MeshRemoveRISCV64Contract",
     "Models/RpcMsgARM64Events", "Models/RpcMsgARM64ExtraEvents", "Models/RpcMsgARM64Sites",
     "Models/RpcMsgX86_64Events", "Models/RpcMsgX86_64ExtraEvents", "Models/RpcMsgX86_64Sites",
     "Requirements/RpcMsgARM64Closing", "Requirements/RpcMsgX86_64Closing",),
    ("Models/RpcMsgARM64Allocator", "Models/RpcMsgARM64Decoder", "Models/RpcMsgARM64Digest",
     "Models/RpcMsgARM64Find", "Models/RpcMsgARM64Invalid", "Models/RpcMsgRISCV64Entry",
     "Models/RpcMsgX86_64Allocator", "Models/RpcMsgX86_64Decoder", "Models/RpcMsgX86_64Digest",
     "Models/RpcMsgX86_64Find", "Models/RpcMsgX86_64Invalid",),
    ("Models/RpcMsgARM64Choice", "Models/RpcMsgARM64Decision", "Models/RpcMsgARM64GatePath",
     "Models/RpcMsgARM64Loop", "Models/RpcMsgARM64Pack", "Models/RpcMsgARM64Rejection",
     "Models/RpcMsgARM64Release", "Models/RpcMsgARM64Room", "Models/RpcMsgRISCV64Events",
     "Models/RpcMsgRISCV64ExtraEvents", "Models/RpcMsgRISCV64Sites", "Models/RpcMsgX86_64Choice",
     "Models/RpcMsgX86_64Decision", "Models/RpcMsgX86_64GatePath", "Models/RpcMsgX86_64Loop",
     "Models/RpcMsgX86_64Pack", "Models/RpcMsgX86_64Rejection", "Models/RpcMsgX86_64Release",
     "Models/RpcMsgX86_64Room", "Requirements/RpcMsgRISCV64Closing",),
    ("Models/RpcMsgARM64Search", "Models/RpcMsgRISCV64Allocator", "Models/RpcMsgRISCV64Decoder",
     "Models/RpcMsgRISCV64Digest", "Models/RpcMsgRISCV64Find", "Models/RpcMsgRISCV64Invalid",
     "Models/RpcMsgX86_64Search",),
    ("Models/RpcMsgRISCV64Choice", "Models/RpcMsgRISCV64Decision", "Models/RpcMsgRISCV64GatePath",
     "Models/RpcMsgRISCV64Loop", "Models/RpcMsgRISCV64Pack", "Models/RpcMsgRISCV64Rejection",
     "Models/RpcMsgRISCV64Release", "Models/RpcMsgRISCV64Room", "Requirements/RpcMsgARM64Execution",
     "Requirements/RpcMsgX86_64Execution",),
    ("Models/RpcMsgRISCV64Search", "Requirements/RpcMsgARM64Pairs", "Requirements/RpcMsgX86_64Pairs",),
    ("Requirements/RpcMsgARM64Equal", "Requirements/RpcMsgRISCV64Execution",
     "Requirements/RpcMsgX86_64Equal",),
    ("Requirements/RpcMsgRISCV64Pairs",),
    ("Requirements/RpcMsgRISCV64Equal",),
)
SUBMISSION = (
    ("RpcMsgARM64Scalar", "RpcMsgGeometry", "RpcMsgRISCV64Decoder", "RpcMsgX86_64Effects",),
    ("RpcMsgARM64StepsPart0", "RpcMsgARM64StepsPart1", "RpcMsgARM64StepsPart2",
     "RpcMsgARM64StepsPart3", "RpcMsgARM64StepsPart4", "RpcMsgARM64StepsPart5",
     "RpcMsgARM64StepsPart6", "RpcMsgARM64StepsPart7", "RpcMsgBuffers", "RpcMsgRISCV64Decode0",
     "RpcMsgRISCV64Decode1", "RpcMsgRISCV64Decode2", "RpcMsgRISCV64Decode3", "RpcMsgRISCV64Decode4",
     "RpcMsgRISCV64Decode5", "RpcMsgRISCV64Decode6", "RpcMsgScan", "RpcMsgX86_64Scalar",),
    ("RpcMsgARM64Steps", "RpcMsgAddress", "RpcMsgBytes", "RpcMsgRISCV64Steps",
     "RpcMsgX86_64StepsPart0", "RpcMsgX86_64StepsPart1", "RpcMsgX86_64StepsPart2",
     "RpcMsgX86_64StepsPart3", "RpcMsgX86_64StepsPart4", "RpcMsgX86_64StepsPart5",
     "RpcMsgX86_64StepsPart6",),
    ("RpcMsgARM64SegmentsPart0", "RpcMsgARM64SegmentsPart1", "RpcMsgARM64SegmentsPart2",
     "RpcMsgARM64SegmentsPart3", "RpcMsgARM64SegmentsPart4", "RpcMsgARM64SegmentsPart5",
     "RpcMsgARM64SegmentsPart6", "RpcMsgARM64SegmentsPart7", "RpcMsgLocal", "RpcMsgRISCV64Fetch",
     "RpcMsgX86_64Steps",),
    ("RpcMsgARM64Segments", "RpcMsgData", "RpcMsgMove", "RpcMsgRISCV64Boundary",
     "RpcMsgX86_64Segments",),
    ("RpcMsgARM64View", "RpcMsgKey", "RpcMsgRISCV64Memory", "RpcMsgX86_64View",),
    ("RpcMsgARM64Begin", "RpcMsgFree", "RpcMsgRISCV64Ops", "RpcMsgX86_64Begin",),
    ("RpcMsgARM64Facts", "RpcMsgRISCV64Recorded", "RpcMsgRISCV64View", "RpcMsgScoreData",
     "RpcMsgX86_64Enter",),
    ("RpcMsgARM64Enter", "RpcMsgChanged", "RpcMsgRISCV64Branch", "RpcMsgX86_64Restore",
     "RpcMsgX86_64Scratch",),
    ("RpcMsgARM64Restore", "RpcMsgARM64Scratch", "RpcMsgRISCV64Flow", "RpcMsgRoomData",
     "RpcMsgX86_64Allocate", "RpcMsgX86_64Branch0", "RpcMsgX86_64Branch1", "RpcMsgX86_64Branch2",
     "RpcMsgX86_64Branch3", "RpcMsgX86_64Branch4", "RpcMsgX86_64Branch5", "RpcMsgX86_64Branch6",
     "RpcMsgX86_64Branch7", "RpcMsgX86_64Byte", "RpcMsgX86_64Capture", "RpcMsgX86_64Clear",
     "RpcMsgX86_64Filter", "RpcMsgX86_64Gate", "RpcMsgX86_64Publish", "RpcMsgX86_64Read",
     "RpcMsgX86_64Record", "RpcMsgX86_64Search", "RpcMsgX86_64Shield", "RpcMsgX86_64Space",
     "RpcMsgX86_64Stage", "RpcMsgX86_64Tick", "RpcMsgX86_64Write",),
    ("RpcMsgARM64Allocate", "RpcMsgARM64Branch0", "RpcMsgARM64Branch1", "RpcMsgARM64Branch2",
     "RpcMsgARM64Branch3", "RpcMsgARM64Branch4", "RpcMsgARM64Branch5", "RpcMsgARM64Branch6",
     "RpcMsgARM64Branch7", "RpcMsgARM64Byte", "RpcMsgARM64Capture", "RpcMsgARM64Clear",
     "RpcMsgARM64Filter", "RpcMsgARM64Gate", "RpcMsgARM64Publish", "RpcMsgARM64Read",
     "RpcMsgARM64Record", "RpcMsgARM64Search", "RpcMsgARM64Shield", "RpcMsgARM64Space",
     "RpcMsgARM64Stage", "RpcMsgARM64Tick", "RpcMsgARM64Write", "RpcMsgHeapPlan",
     "RpcMsgRISCV64Begin", "RpcMsgRISCV64Jump", "RpcMsgX86_64Invoke0", "RpcMsgX86_64Invoke1",
     "RpcMsgX86_64Invoke2", "RpcMsgX86_64Transfer",),
    ("RpcMsgARM64Invoke0", "RpcMsgARM64Invoke1", "RpcMsgARM64Invoke2", "RpcMsgARM64Transfer",
     "RpcMsgHeapMemory", "RpcMsgRISCV64Enter", "RpcMsgX86_64Copy", "RpcMsgX86_64DecodeField",
     "RpcMsgX86_64Digest", "RpcMsgX86_64Find", "RpcMsgX86_64InvalidABI",),
    ("RpcMsgARM64Copy", "RpcMsgARM64DecodeField", "RpcMsgARM64Digest", "RpcMsgARM64Find",
     "RpcMsgARM64InvalidABI", "RpcMsgDelivery", "RpcMsgRISCV64Restore", "RpcMsgRISCV64Scratch",
     "RpcMsgX86_64Penalty", "RpcMsgX86_64Prepare",),
    ("RpcMsgARM64Penalty", "RpcMsgARM64Prepare", "RpcMsgRISCV64Allocate", "RpcMsgRISCV64Branch0",
     "RpcMsgRISCV64Branch1", "RpcMsgRISCV64Branch2", "RpcMsgRISCV64Branch3", "RpcMsgRISCV64Branch4",
     "RpcMsgRISCV64Branch5", "RpcMsgRISCV64Branch6", "RpcMsgRISCV64Branch7", "RpcMsgRISCV64Byte",
     "RpcMsgRISCV64Capture", "RpcMsgRISCV64Clear", "RpcMsgRISCV64Filter", "RpcMsgRISCV64Gate",
     "RpcMsgRISCV64Publish", "RpcMsgRISCV64Read", "RpcMsgRISCV64Record", "RpcMsgRISCV64Search",
     "RpcMsgRISCV64Shield", "RpcMsgRISCV64Space", "RpcMsgRISCV64Stage", "RpcMsgRISCV64Tick",
     "RpcMsgRISCV64Write", "RpcMsgRecords", "RpcMsgX86_64Collect", "RpcMsgX86_64Pack",),
    ("RpcMsgARM64Collect", "RpcMsgARM64Pack", "RpcMsgRISCV64Invoke0", "RpcMsgRISCV64Invoke1",
     "RpcMsgRISCV64Invoke2", "RpcMsgRISCV64Transfer", "RpcMsgX86_64Decode", "RpcMsgX86_64Lookup",
     "RpcMsgX86_64Start",),
    ("RpcMsgARM64Decode", "RpcMsgARM64Lookup", "RpcMsgARM64Start", "RpcMsgRISCV64Copy",
     "RpcMsgRISCV64DecodeField", "RpcMsgRISCV64Digest", "RpcMsgRISCV64Find",
     "RpcMsgRISCV64InvalidABI", "RpcMsgX86_64Choice", "RpcMsgX86_64Decision", "RpcMsgX86_64Reject",
     "RpcMsgX86_64Reserve",),
    ("RpcMsgARM64Choice", "RpcMsgARM64Decision", "RpcMsgARM64Reject", "RpcMsgARM64Reserve",
     "RpcMsgRISCV64Penalty", "RpcMsgRISCV64Prepare", "RpcMsgX86_64Heap",),
    ("RpcMsgARM64Heap", "RpcMsgRISCV64Collect", "RpcMsgRISCV64Pack", "RpcMsgX86_64Details",),
    ("RpcMsgARM64Details", "RpcMsgRISCV64Decode", "RpcMsgRISCV64Lookup", "RpcMsgRISCV64Start",
     "RpcMsgX86_64Fill",),
    ("RpcMsgARM64Fill", "RpcMsgRISCV64Choice", "RpcMsgRISCV64Decision", "RpcMsgRISCV64Reject",
     "RpcMsgRISCV64Reserve", "RpcMsgX86_64Action", "RpcMsgX86_64Note",),
    ("RpcMsgARM64Action", "RpcMsgARM64Note", "RpcMsgRISCV64Heap", "RpcMsgX86_64Ending",),
    ("RpcMsgARM64Ending", "RpcMsgRISCV64Details", "RpcMsgX86_64Send",),
    ("RpcMsgARM64Send", "RpcMsgRISCV64Fill", "RpcMsgX86_64Selected",),
    ("RpcMsgARM64Selected", "RpcMsgRISCV64Action", "RpcMsgRISCV64Note", "RpcMsgX86_64Complete",),
    ("RpcMsgARM64Complete", "RpcMsgRISCV64Ending", "RpcMsgX86_64Unique",),
    ("RpcMsgARM64Unique", "RpcMsgRISCV64Send", "RpcMsgX86_64Pairs",),
    ("RpcMsgARM64Pairs", "RpcMsgRISCV64Selected", "RpcMsgX86_64Cost",),
    ("RpcMsgARM64Cost", "RpcMsgRISCV64Complete", "RpcMsgX86_64Bounds",),
    ("RpcMsgARM64Bounds", "RpcMsgRISCV64Unique", "RpcMsgX86_64Equal",),
    ("RpcMsgARM64Equal", "RpcMsgRISCV64Pairs",),
    ("RpcMsgRISCV64Cost",),
    ("RpcMsgRISCV64Bounds",),
    ("RpcMsgRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+LeanRV64D.DecodeExt", "+X86.Effects", "+X86.Theorems", "+X86.SoftFloat", "+Arm64.Trusted.ISA.Float",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.RpcMsg" then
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
    if len(prior) != 12751:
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

    # The SHA closure is reviewed at a separate pin. Stage and build it
    # independently before any candidate provider becomes visible.
    sha_root = root / "sha"
    sources = runpy.run_path(str(args.trusted / "verification/sha256/prepare.py"))["stage"](sha_root)

    def compile_sha(name):
        artifact = modules / (name + ".olean")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        run(compiler + ["-Dlinter.unusedSimpArgs=false", f"--root={sha_root}",
                        "-o", str(artifact), str(sources[name])])

    from graphlib import TopologicalSorter
    graph = TopologicalSorter()
    for name, source in sources.items():
        deps = {dep.replace(".", "/") for dep in re.findall(
            r"^(?:public |private |meta )*import (?:all )?([\w.]+)", source.read_text(), re.M)}
        graph.add(name, *sorted(deps & sources.keys()))
    graph.prepare()
    with ThreadPoolExecutor(max_workers=min(os.cpu_count() or 2, 8)) as workers:
        while graph.is_active():
            group = graph.get_ready()
            list(workers.map(compile_sha, group))
            graph.done(*group)
    print(f"SHA-256 PIN PASS {len(sources)} modules", flush=True)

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
        filename = f"RpcMsg{isa}Equal"
        prefix = f"Libp2p.RpcMsg.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="rpc-msg-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
