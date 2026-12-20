#!/usr/bin/env python3
"""Check the Gossipsub partial message handling Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/rpc-partial")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "ac377afe59311e84812a4f9722b2dfecfe5a3fdf"
PRIOR_CANDIDATE = "22762f945a6ddcc6f9f414d09056c4b4812e286a"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Control", "BehaviourPenaltyRISCV64Decode", "BehaviourPenaltyRounding",
     "CheckAddrRISCV64Decode", "GSAllocRISCV64Decode", "GSAllocReference", "GSPushFields",
     "GSPushRISCV64Decode", "GSRpcRISCV64Decode", "GSSendSubRISCV64Decode",
     "GossipOutReadyRISCV64Decode", "HashARM64Steps", "HashRISCV64Decode", "HashRISCV64Interleavings",
     "HashX86_64Steps", "HeapFreeMetadata", "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique",
     "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxFindLayout",
     "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundPlan", "KeepOutboundRISCV64Decode", "KeepOutboundReference",
     "ListOutboundRISCV64Decode", "ListOutboundRISCV64Interleavings", "MeshRemoveRISCV64Steps",
     "MsPutRISCV64Decode", "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps",
     "MuxRstRISCV64Decode", "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings",
     "OnStreamCloseReference", "OnStreamCloseX86_64Steps", "PbNextRISCV64Decode", "PbNextReference",
     "PeerConnsRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QFinRISCV64Decode",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "RandomBlockReference", "ScoreInvalidRISCV64Decode", "ScoreInvalidReference",
     "ShellEventRISCV64Decode", "ShellEventRISCV64Interleavings", "ShellEventReference",
     "ShellEventX86_64Steps", "ShellLayoutReference", "ShuffleOrder", "StreamAppendARM64Steps",
     "StreamFreeRISCV64Decode", "StreamFreeRISCV64Timing", "StreamFreeReference",
     "StreamResetRISCV64Decode", "TopicFindRISCV64Decode", "TopicFindRISCV64Interleavings",
     "TopicFindReference", "TopicFindX86_64Steps",),
    ("BehaviourPenaltyRISCV64Fetch", "BehaviourPenaltyRISCV64Jam", "BehaviourPenaltyRISCV64Normalize",
     "BehaviourPenaltyRISCV64PublicTrace", "BehaviourPenaltyRISCV64SumNormalize",
     "BehaviourPenaltyUnits", "CheckAddrRISCV64Fetch", "FieldBytesReference", "GSAllocRISCV64Fetch",
     "GSAllocRISCV64Unique", "GSPushRISCV64Fetch", "GSPushRISCV64Unique", "GSRpcRISCV64Fetch",
     "GSSendSubRISCV64Fetch", "GossipOutReadyRISCV64Fetch", "HashARM64", "HashARM64Concurrency",
     "HashRISCV64Fetch", "HashX86_64", "HashX86_64Concurrency", "HeapFreeFields",
     "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds",
     "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundCursor", "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch",
     "MeshRemoveRISCV64Fetch", "MsPutRISCV64Fetch", "MsPutRISCV64Steps", "MuxRstRISCV64Fetch",
     "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments",
     "PbNextRISCV64Fetch", "PbNextX86_64Steps", "PeerConnsRISCV64Steps", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch",
     "RandomBlockPack", "ScoreInvalidRISCV64Fetch", "ScoreInvalidRISCV64Unique", "SeenFindReference",
     "ShellEventRISCV64Fetch", "ShellEventRISCV64Steps", "ShellEventX86_64Locality",
     "ShellEventX86_64Segments", "ShellLayoutARM64Steps", "StreamFreeRISCV64Fetch",
     "StreamResetRISCV64Fetch", "StreamResetRISCV64Unique", "TopicFindBounds",
     "TopicFindRISCV64Fetch", "TopicFindRISCV64Steps", "TopicFindX86_64Locality",
     "TopicFindX86_64Segments",),
    ("BehaviourPenaltyRISCV64AlignmentMath", "BehaviourPenaltyRISCV64CountRound",
     "BehaviourPenaltyRISCV64Finish", "BehaviourPenaltyRISCV64Retire", "CheckAddrRISCV64Steps",
     "CtlPruneReference", "HashARM64Equal", "HashRISCV64Boundary", "HashX86_64Equal", "HeapFreeWords",
     "IdLessRISCV64Boundary", "IdxFindARM64Steps", "IdxFindAccess", "IdxFindRISCV64RAM",
     "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "KeepOutboundWalk", "ListOutboundRISCV64Boundary",
     "ListOutboundRISCV64Steps", "MsPutRISCV64RAM", "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps",
     "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready",
     "PbNextX86_64Segments", "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps", "QEventRISCV64Boundary",
     "QEventRISCV64Steps", "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "RandomBlockMaterial",
     "ScoreInvalidRISCV64Deterministic", "ShellEventARM64Steps", "ShellEventRISCV64RAM",
     "ShellEventX86_64Loop", "ShellEventX86_64Schedule", "TopicFindARM64Steps", "TopicFindAccess",
     "TopicFindRISCV64RAM", "TopicFindX86_64Loop", "TopicFindX86_64Schedule",),
    ("BehaviourPenaltyRISCV64CountPath", "BehaviourPenaltyRISCV64RoundLeaf",
     "BehaviourPenaltyRISCV64Scalar", "CtlPruneGeometry", "GSAllocRISCV64Boundary", "GSAllocWords",
     "GSPushRISCV64Boundary", "GSRpcRISCV64Boundary", "GSSendSubRISCV64Boundary",
     "GossipOutReadyRISCV64Boundary", "HashRISCV64Support", "HeapFreeRISCV64Boundary",
     "IdLessRISCV64Support", "IdxFindARM64Frame", "IdxFindARM64Schedule", "IdxFindRISCV64Boundary",
     "IdxFindX86_64Bytes", "KeepOutboundSearch", "ListOutboundRISCV64", "MsPutRISCV64Boundary",
     "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary", "PbNextARM64Steps",
     "PbNextRISCV64Boundary", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QFinRISCV64Boundary", "QStreamOfRISCV64Support", "RandomBlockGeometry",
     "ScoreInvalidRISCV64Boundary", "SeenFindTransport", "ShellEventARM64Frame",
     "ShellEventARM64Schedule", "ShellEventRISCV64Boundary", "ShellEventX86_64Call",
     "StreamFreeRISCV64Boundary", "StreamResetFields", "StreamResetRISCV64Boundary",
     "TopicFindARM64Frame", "TopicFindARM64Schedule", "TopicFindRISCV64Boundary",
     "TopicFindX86_64Bytes",),
    ("BehaviourPenaltyRISCV64AlignWord", "BehaviourPenaltyRISCV64Arithmetic",
     "BehaviourPenaltyRISCV64Boundary", "BehaviourPenaltyRISCV64Registers", "CtlPruneBuffers",
     "GSAllocRISCV64Safe", "GSRpcWords", "HashRISCV64", "IdLessRISCV64", "IdxFindARM64Loop",
     "IdxFindRISCV64Locality", "IdxFindX86_64Traverse", "KeepOutboundLoops",
     "KeepOutboundRISCV64Boundary", "MsPutRISCV64Locality", "OnStreamCloseARM64Ready",
     "OnStreamCloseRISCV64Locality", "PbNextARM64Segments", "PeerReleaseARM64Loop",
     "RandomBlockBounds", "ShellEventARM64Loop", "ShellEventRISCV64Locality", "ShellEventX86_64Equal",
     "StreamResetView", "TopicFindARM64Loop", "TopicFindRISCV64Locality", "TopicFindX86_64Traverse",),
    ("ActionReserveX86_64Equal", "BehaviourPenaltyRISCV64AlignPath", "BehaviourPenaltyRISCV64Refine",
     "BehaviourPenaltyRISCV64RoundedPath", "CtlPruneAddress", "GSRpcEdits", "GSRpcLimits",
     "HashRISCV64Equal", "IdxFindARM64Bytes", "IdxFindRISCV64Path", "IdxFindX86_64Call",
     "KeepOutboundRISCV64Scalar", "KeepOutboundSimulation", "MsPutRISCV64Path",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "RandomBlockLocals", "ShellEventARM64Call",
     "ShellEventRISCV64Path", "StreamResetTrailer", "TopicFindARM64Bytes", "TopicFindRISCV64Path",
     "TopicFindX86_64Call",),
    ("BehaviourPenaltyRISCV64Fields", "BehaviourPenaltyRISCV64FinitePath",
     "BehaviourPenaltyRISCV64Schedule", "BehaviourPenaltyRISCV64Sort", "GSSendExtWords",
     "GSSendSubWords", "IdxFindARM64Traverse", "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar",
     "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsPutRISCV64Observations",
     "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar",
     "PeerReleaseARM64Equal", "RandomBelowGeometry", "ShellEventARM64Equal",
     "ShellEventRISCV64Observations", "ShellEventRISCV64Scalar", "TopicFindARM64Traverse",
     "TopicFindRISCV64Observations", "TopicFindRISCV64Scalar", "TopicFindX86_64Equal",),
    ("ActionReserveARM64Equal", "BehaviourPenaltyRISCV64Entry",
     "BehaviourPenaltyRISCV64FiniteReference", "BehaviourPenaltyRISCV64Invariants", "GSSendSubSpan",
     "GossipOutReadyReference", "IdxFindARM64Call", "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access",
     "MsPutRISCV64Branches", "MsPutRISCV64Ops", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory",
     "PeerEvictX86_64Memory", "RandomBelowFrame", "ShellEventRISCV64Branches", "ShellEventRISCV64Ops",
     "TopicFindARM64Call", "TopicFindRISCV64Ops",),
    ("BehaviourPenaltyRISCV64Loads", "BehaviourPenaltyRISCV64Numeric", "BehaviourPenaltyRISCV64Tail",
     "GSAllocRISCV64Memory", "GSPushRISCV64Memory", "GSRpcRISCV64Memory", "GSSendSubRISCV64Memory",
     "GossipOutReadyRISCV64Memory", "HeapFreeRISCV64Memory", "IdxFindARM64Equal",
     "KeepOutboundRISCV64Memory", "MsPutRISCV64Store", "OnStreamCloseRISCV64Return",
     "PbNextARM64Memory", "PbNextRISCV64Memory", "PbNextX86_64Memory", "PeerEvictARM64Setup",
     "PeerEvictX86_64Setup", "QFinRISCV64Ops", "ScoreInvalidRISCV64Ops",
     "ScoreRejectedRISCV64CounterTail", "ShellEventRISCV64Setup", "ShellEventRISCV64Store",
     "ShuffleGeometry", "StreamFreeRISCV64Memory", "StreamResetRISCV64Memory", "TopicFindARM64Equal",
     "TopicFindRISCV64Store",),
    ("BehaviourPenaltyRISCV64Middle", "GSAllocRISCV64Ops", "GSPushRISCV64Ops", "GSRpcRISCV64Ops",
     "GSSendSubRISCV64Ops", "GossipOutReadyRISCV64Ops", "HeapFreeRISCV64Ops",
     "KeepOutboundRISCV64BranchOps", "KeepOutboundRISCV64Move", "KeepOutboundRISCV64Spill",
     "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops", "PbNextARM64Invariant", "PbNextRISCV64Ops",
     "PbNextX86_64Invariant", "PeerEvictARM64Unique", "PeerEvictARM64Visit",
     "ScoreInvalidRISCV64Recorded", "ShellEventRISCV64Return", "StreamFreeRISCV64Ops",
     "StreamResetRISCV64Ops", "TopicFindRISCV64Return",),
    ("BehaviourPenaltyRISCV64Call", "GSAllocRISCV64Recorded", "GSPushRISCV64Recorded",
     "GSRpcRISCV64Recorded", "GSSendSubRISCV64Recorded", "GossipOutReadyRISCV64Recorded",
     "HeapFreeRISCV64Recorded", "KeepOutboundRISCV64Saved", "MsPutRISCV64Loop", "PbNextARM64Advance",
     "PbNextARM64Enter", "PbNextARM64Exit", "PbNextARM64FixedLast", "PbNextARM64FixedMore",
     "PbNextARM64Integer", "PbNextARM64Narrow", "PbNextARM64NarrowShort", "PbNextARM64NoInput",
     "PbNextARM64Overflow", "PbNextARM64Oversize", "PbNextARM64Short", "PbNextARM64Slice",
     "PbNextARM64Start", "PbNextARM64Tenth", "PbNextARM64Terminal", "PbNextARM64Unknown",
     "PbNextARM64Wide", "PbNextARM64WideShort", "PbNextARM64WireBytes", "PbNextARM64WireZero",
     "PbNextARM64Zero", "PbNextRISCV64Recorded", "PbNextX86_64Advance", "PbNextX86_64Enter",
     "PbNextX86_64Exit", "PbNextX86_64FixedLast", "PbNextX86_64FixedMore", "PbNextX86_64Integer",
     "PbNextX86_64Narrow", "PbNextX86_64NarrowShort", "PbNextX86_64NoInput", "PbNextX86_64Overflow",
     "PbNextX86_64Oversize", "PbNextX86_64Short", "PbNextX86_64Slice", "PbNextX86_64Start",
     "PbNextX86_64Tenth", "PbNextX86_64Terminal", "PbNextX86_64Unknown", "PbNextX86_64Wide",
     "PbNextX86_64WideShort", "PbNextX86_64WireBytes", "PbNextX86_64WireZero", "PbNextX86_64Zero",
     "PeerEvictARM64Dispatch", "ScoreInvalidRISCV64Branch", "ScoreRejectedRISCV64CounterCall",
     "ShellEventRISCV64Loop", "StreamFreeRISCV64Recorded", "StreamResetRISCV64Recorded",
     "TopicFindRISCV64Setup",),
    ("BehaviourPenaltyRISCV64Equal", "GSAllocRISCV64Branch", "HeapFreeRISCV64Branch",
     "HeapFreeRISCV64Scalar", "KeepOutboundRISCV64Data", "MsPutRISCV64Setup", "PbNextARM64Execution",
     "PbNextRISCV64Delta", "PbNextX86_64Execution", "PeerEvictARM64Call", "ShellEventRISCV64Call",
     "StreamFreeRISCV64Delta", "StreamResetRISCV64Branch", "TopicFindRISCV64Iteration",),
    ("HeapFreeRISCV64Loop", "KeepOutboundRISCV64Restore", "MsPutRISCV64Call", "PbNextARM64Equal",
     "PbNextX86_64Equal", "PeerEvictARM64Finish", "ShellEventRISCV64Equal", "TopicFindRISCV64Loop",),
    ("ActionReserveRISCV64Equal", "HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1",
     "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00",
     "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11",
     "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0",
     "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0",
     "HeapFreeRISCV64Top1", "KeepOutboundRISCV64Return", "MsPutRISCV64Equal", "PeerEvictARM64Safety",
     "TopicFindRISCV64Call",),
    ("GSAllocRISCV64Ready", "HeapFreeRISCV64Walk", "KeepOutboundRISCV64Control",
     "PeerEvictARM64Equal", "TopicFindRISCV64Equal",),
    ("GSAllocRISCV64Control", "HeapFreeRISCV64Finish", "KeepOutboundRISCV64Branch",),
    ("GSAllocRISCV64Frame", "HeapFreeRISCV64Safety", "KeepOutboundRISCV64LoopState",),
    ("GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow",
     "GSAllocRISCV64Init", "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split",
     "GSAllocRISCV64Start", "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "HeapFreeRISCV64Equal",
     "KeepOutboundRISCV64CellOps",),
    ("GSAllocRISCV64Equal", "GSPushRISCV64Frame", "ScoreInvalidRISCV64Finish",
     "StreamResetRISCV64Frame",),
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
     "Models/QStreamOfRISCV64", "Models/RISCV64FFlags", "Models/ShellEventRISCV64",
     "Models/TopicFindRISCV64", "Models/TopicTidyRISCV64", "Models/VarintGetX86_64",
     "Models/VarintPutARM64", "Proofs/VarintPutRISCV64Concurrency", "Reference/AppStream",
     "Reference/BehaviourPenalty", "Reference/CheckAddr", "Reference/Copy", "Reference/Decay",
     "Reference/GsReady", "Reference/Hash", "Reference/HeapFree", "Reference/IdLess",
     "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs", "Reference/MplexHeader",
     "Reference/MsPut", "Reference/MuxRst", "Reference/PBSize", "Reference/PartialFlags",
     "Reference/PeerRelease", "Reference/PeerTopicAt", "Reference/QStreamBind",
     "Reference/RandomBlock", "Reference/SeenArgs", "Reference/SeenDelivered", "Reference/ShellEvent",
     "Reference/ShellLayout", "Reference/StreamAppend", "Reference/StreamIndex", "Reference/TopicAt",
     "Reference/TopicTidy", "Reference/VarintGet",),
    ("Models/BehaviourPenaltyRISCV64", "Models/Copy", "Models/DecayRISCV64", "Models/HashARM64",
     "Models/HashX86_64", "Models/IdxAddARM64", "Models/MplexHeaderARM64", "Models/MsPutX86_64",
     "Models/MuxRstRISCV64RAM", "Models/PartialFlagsARM64", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/RandomBlockPack", "Models/SeenDeliveredARM64",
     "Models/ShellEventARM64", "Models/ShellEventX86_64", "Models/StreamAppendARM64",
     "Models/TopicAtARM64", "Models/VarintGet", "Proofs/HandleX86_64Steps", "Proofs/MplexHeader",
     "Proofs/MplexHeaderRISCV64Concurrency", "Proofs/TopicTidyRISCV64Decode",
     "Proofs/VarintGetReference", "Reference/ActionReserve", "Reference/GSAlloc", "Reference/GSPush",
     "Reference/IdxFind", "Reference/OnStreamClose", "Reference/Params", "Reference/PbNext",
     "Reference/PeerEvict", "Reference/QStreamOf", "Reference/RandomBelow",
     "Reference/StreamRemoteFin", "Reference/StreamReset", "Reference/TopicFind",
     "Reference/WantsPartial", "Requirements/BehaviourPenaltyARM64",
     "Requirements/BehaviourPenaltyX86_64", "Requirements/HashRISCV64", "Requirements/HeapFree",
     "Requirements/IdLessRISCV64",),
    ("Models/BehaviourPenaltyRISCV64Scalar", "Models/CopyARM64", "Models/DecayRISCV64Scalar",
     "Models/HashRISCV64Schedule", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxFindARM64", "Models/IdxFindRISCV64Contract",
     "Models/IdxFindX86_64", "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PbNextARM64", "Models/PbNextX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseRISCV64Contract", "Models/PeerReleaseX86_64Contract",
     "Models/RandomBlockMaterial", "Models/SeenDeliveredARM64Contract",
     "Models/ShellEventARM64Contract", "Models/ShellEventRISCV64Contract",
     "Models/ShellEventX86_64Contract", "Models/TopicFindARM64", "Models/TopicFindRISCV64Contract",
     "Models/TopicFindX86_64", "Models/WantsPartialARM64", "Proofs/Copy",
     "Proofs/MplexHeaderRISCV64Execution", "Proofs/TopicTidyRISCV64Steps", "Proofs/VarintGetLoop",
     "Reference/FieldBytes", "Reference/QFin", "Reference/RpcPartial", "Reference/ScoreInvalid",
     "Reference/ScoreMeshLeave", "Reference/SeenFind", "Reference/Shuffle", "Reference/StreamFree",
     "Requirements/BehaviourPenaltyARM64Equal", "Requirements/BehaviourPenaltyX86_64Equal",
     "Requirements/GSAlloc", "Requirements/GSPush", "Requirements/HashARM64",
     "Requirements/HashX86_64", "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstRISCV64",
     "Requirements/PbNext", "Requirements/QStreamOfRISCV64", "Requirements/StreamRemoteFin",
     "Requirements/StreamReset", "Requirements/TopicAtARM64",),
    ("Models/GSAllocRISCV64", "Models/GSPushRISCV64", "Models/HeapFreeRISCV64",
     "Models/HeapFreeX86_64", "Models/IdxFindARM64Contract", "Models/IdxFindRISCV64Schedule",
     "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PartialFlagsARM64Contract",
     "Models/PbNextRISCV64", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/QFinNotifyRISCV64", "Models/QFinRISCV64", "Models/QStreamOfRISCV64Schedule",
     "Models/RandomBlockGeometry", "Models/RpcPartialRISCV64", "Models/ScoreInvalidRISCV64",
     "Models/ScoreMeshLeaveRISCV64", "Models/ShellEventRISCV64Schedule", "Models/StreamFreeRISCV64",
     "Models/StreamResetRISCV64", "Models/TopicFindARM64Contract", "Models/TopicFindRISCV64Schedule",
     "Models/TopicFindX86_64Contract", "Proofs/CopyARM64Steps", "Proofs/VarintGetX86_64",
     "Reference/MeshRemove", "Reference/PBVarint", "Requirements/ActionReserveARM64Equal",
     "Requirements/ActionReserveX86_64Equal", "Requirements/BehaviourPenaltyRISCV64",
     "Requirements/DecayRISCV64", "Requirements/FieldBytes", "Requirements/HashARM64Equal",
     "Requirements/HashRISCV64Equal", "Requirements/HashX86_64Equal",
     "Requirements/KeepOutboundRISCV64Access", "Requirements/MplexHeaderRISCV64Equal",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/QFinNotify", "Requirements/RpcPartial", "Requirements/ScoreInvalid",
     "Requirements/ScoreMeshLeave", "Requirements/ShellEventARM64Equal",
     "Requirements/ShellEventX86_64Equal", "Requirements/StreamFree",
     "Requirements/TopicAtARM64Equal",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/MeshRemoveRISCV64", "Models/PbNextARM64Contract",
     "Models/PbNextX86_64Contract", "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/RandomBlockBounds", "Models/RpcPartialCursor", "Proofs/VarintGetX86_64Replay",
     "Reference/CtlPrune", "Reference/PBHead", "Requirements/ActionReserveRISCV64Equal",
     "Requirements/BehaviourPenaltyRISCV64Execution", "Requirements/DecayRISCV64Equal",
     "Requirements/IdxFindARM64Equal", "Requirements/IdxFindX86_64Equal", "Requirements/MeshRemove",
     "Requirements/MsPutRISCV64Equal", "Requirements/OnStreamCloseARM64Equal",
     "Requirements/OnStreamCloseRISCV64Equal", "Requirements/OnStreamCloseX86_64Equal",
     "Requirements/PartialFlagsARM64Equal", "Requirements/QFin",
     "Requirements/ShellEventRISCV64Equal", "Requirements/TopicFindARM64Equal",
     "Requirements/TopicFindRISCV64Equal", "Requirements/TopicFindX86_64Equal",),
    ("Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/PbNextRISCV64Contract",
     "Models/RandomBelowGeometry", "Models/RpcPartialARM64", "Models/RpcPartialX86_64",
     "Models/ScoreMeshLeaveARM64", "Models/ScoreMeshLeaveX86_64", "Models/StreamResetARM64",
     "Models/StreamResetX86_64", "Proofs/VarintGetX86_64Terminal", "Reference/GSRpc",
     "Requirements/BehaviourPenaltyRISCV64Equal", "Requirements/CtlPrune",
     "Requirements/PbNextARM64Equal", "Requirements/PbNextX86_64Equal",
     "Requirements/PeerEvictARM64Equal", "Requirements/WantsPartialARM64",),
    ("Models/GSAllocRISCV64Contract", "Models/GSPushRISCV64Contract", "Models/GSRpcRISCV64",
     "Models/QFinNotifyRISCV64Contract", "Models/RandomBelowBounds", "Models/RpcPartialARM64Contract",
     "Models/ScoreInvalidRISCV64Contract", "Models/ShuffleGeometry",
     "Models/StreamResetARM64Contract", "Models/StreamResetRISCV64Contract",
     "Models/StreamResetX86_64Contract", "Proofs/VarintGetX86_64Payload", "Reference/GSSendExt",
     "Reference/GSSendSub", "Requirements/GSRpc", "Requirements/HeapFreeRISCV64Equal",
     "Requirements/PbNextRISCV64Equal", "Requirements/StreamAppendARM64",),
    ("Models/GSRpcRISCV64Contract", "Models/GSSendExtRISCV64", "Models/GSSendSubRISCV64",
     "Models/QFinRISCV64Contract", "Models/RpcPartialARM64Entry", "Models/RpcPartialX86_64Contract",
     "Models/ScoreMeshLeaveARM64Contract", "Models/ScoreMeshLeaveX86_64Contract",
     "Reference/GossipOutReady", "Requirements/GSAllocRISCV64Equal",
     "Requirements/GSPushRISCV64Equal", "Requirements/GSSendExt", "Requirements/GSSendSub",
     "Requirements/ScoreInvalidRISCV64Equal", "Requirements/StreamResetRISCV64Equal",),
    ("Models/GSSendExtRISCV64Contract", "Models/GSSendSubRISCV64Contract",
     "Models/GossipOutReadyRISCV64", "Models/RpcPartialARM64Events", "Models/RpcPartialARM64Sites",
     "Models/RpcPartialX86_64Entry", "Models/ScoreMeshLeaveRISCV64Contract",
     "Models/StreamFreeRISCV64Contract", "Requirements/GSRpcRISCV64Equal",
     "Requirements/GossipOutReady", "Requirements/RpcPartialARM64Closing",),
    ("Models/RpcPartialARM64Decoder", "Models/RpcPartialARM64Digest", "Models/RpcPartialARM64Find",
     "Models/RpcPartialARM64Reserve", "Models/RpcPartialX86_64Events", "Models/RpcPartialX86_64Sites",
     "Requirements/GSSendExtRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",
     "Requirements/RpcPartialX86_64Closing", "Requirements/ScoreMeshLeaveRISCV64Equal",
     "Requirements/StreamFreeRISCV64Equal",),
    ("Models/GossipOutReadyRISCV64Contract", "Models/MeshRemoveRISCV64Contract",
     "Models/RpcPartialARM64DeliveryPath", "Models/RpcPartialARM64GatePath",
     "Models/RpcPartialARM64Loop", "Models/RpcPartialARM64Output", "Models/RpcPartialARM64Pack",
     "Models/RpcPartialARM64Space", "Models/RpcPartialX86_64Decoder", "Models/RpcPartialX86_64Digest",
     "Models/RpcPartialX86_64Find", "Models/RpcPartialX86_64Reserve",),
    ("Models/RpcPartialARM64Search", "Models/RpcPartialRISCV64Entry",
     "Models/RpcPartialX86_64DeliveryPath", "Models/RpcPartialX86_64GatePath",
     "Models/RpcPartialX86_64Loop", "Models/RpcPartialX86_64Output", "Models/RpcPartialX86_64Pack",
     "Models/RpcPartialX86_64Space",),
    ("Models/RpcPartialRISCV64Events", "Models/RpcPartialRISCV64Sites",
     "Models/RpcPartialX86_64Search", "Requirements/RpcPartialARM64Execution",
     "Requirements/RpcPartialRISCV64Closing",),
    ("Models/RpcPartialRISCV64Decoder", "Models/RpcPartialRISCV64Digest",
     "Models/RpcPartialRISCV64Find", "Models/RpcPartialRISCV64Reserve",
     "Requirements/RpcPartialARM64Pairs", "Requirements/RpcPartialX86_64Execution",),
    ("Models/RpcPartialRISCV64DeliveryPath", "Models/RpcPartialRISCV64GatePath",
     "Models/RpcPartialRISCV64Loop", "Models/RpcPartialRISCV64Output", "Models/RpcPartialRISCV64Pack",
     "Models/RpcPartialRISCV64Space", "Requirements/RpcPartialARM64Equal",
     "Requirements/RpcPartialX86_64Pairs",),
    ("Models/RpcPartialRISCV64Search", "Requirements/RpcPartialX86_64Equal",),
    ("Requirements/RpcPartialRISCV64Execution",),
    ("Requirements/RpcPartialRISCV64Pairs",),
    ("Requirements/RpcPartialRISCV64Equal",),
)
SUBMISSION = (
    ("RpcPartialARM64Scalar", "RpcPartialGeometry", "RpcPartialRISCV64Decoder",
     "RpcPartialX86_64Effects",),
    ("RpcPartialARM64StepsPart0", "RpcPartialARM64StepsPart1", "RpcPartialARM64StepsPart2",
     "RpcPartialARM64StepsPart3", "RpcPartialARM64StepsPart4", "RpcPartialARM64StepsPart5",
     "RpcPartialBuffers", "RpcPartialRISCV64Decode0", "RpcPartialRISCV64Decode1",
     "RpcPartialRISCV64Decode2", "RpcPartialRISCV64Decode3", "RpcPartialRISCV64Decode4",
     "RpcPartialRISCV64Decode5", "RpcPartialScan", "RpcPartialX86_64Scalar",),
    ("RpcPartialARM64Steps", "RpcPartialAddress", "RpcPartialBytes", "RpcPartialRISCV64Steps",
     "RpcPartialX86_64StepsPart0", "RpcPartialX86_64StepsPart1", "RpcPartialX86_64StepsPart2",
     "RpcPartialX86_64StepsPart3", "RpcPartialX86_64StepsPart4", "RpcPartialX86_64StepsPart5",),
    ("RpcPartialARM64SegmentsPart0", "RpcPartialARM64SegmentsPart1", "RpcPartialARM64SegmentsPart2",
     "RpcPartialARM64SegmentsPart3", "RpcPartialARM64SegmentsPart4", "RpcPartialARM64SegmentsPart5",
     "RpcPartialLocal", "RpcPartialRISCV64Fetch", "RpcPartialX86_64Steps",),
    ("RpcPartialARM64Segments", "RpcPartialData", "RpcPartialMove", "RpcPartialRISCV64Boundary",
     "RpcPartialX86_64Segments",),
    ("RpcPartialARM64View", "RpcPartialKey", "RpcPartialRISCV64Memory", "RpcPartialX86_64View",),
    ("RpcPartialARM64Begin", "RpcPartialPayload", "RpcPartialRISCV64Ops", "RpcPartialX86_64Begin",),
    ("RpcPartialARM64Facts", "RpcPartialRISCV64Recorded", "RpcPartialRISCV64View", "RpcPartialRoom",
     "RpcPartialX86_64Enter",),
    ("RpcPartialARM64Enter", "RpcPartialRISCV64Branch", "RpcPartialRecord", "RpcPartialX86_64Restore",
     "RpcPartialX86_64Scratch",),
    ("RpcPartialARM64Restore", "RpcPartialARM64Scratch", "RpcPartialRISCV64Flow",
     "RpcPartialX86_64Branch0", "RpcPartialX86_64Branch1", "RpcPartialX86_64Branch2",
     "RpcPartialX86_64Branch3", "RpcPartialX86_64Branch4", "RpcPartialX86_64Branch5",
     "RpcPartialX86_64Byte", "RpcPartialX86_64Capture", "RpcPartialX86_64Delivery",
     "RpcPartialX86_64Emit", "RpcPartialX86_64Gate", "RpcPartialX86_64Outcome",
     "RpcPartialX86_64Read", "RpcPartialX86_64Reserve", "RpcPartialX86_64Shield",
     "RpcPartialX86_64Stage", "RpcPartialX86_64Tick",),
    ("RpcPartialARM64Branch0", "RpcPartialARM64Branch1", "RpcPartialARM64Branch2",
     "RpcPartialARM64Branch3", "RpcPartialARM64Branch4", "RpcPartialARM64Branch5",
     "RpcPartialARM64Byte", "RpcPartialARM64Capture", "RpcPartialARM64Delivery",
     "RpcPartialARM64Emit", "RpcPartialARM64Gate", "RpcPartialARM64Outcome", "RpcPartialARM64Read",
     "RpcPartialARM64Reserve", "RpcPartialARM64Shield", "RpcPartialARM64Stage", "RpcPartialARM64Tick",
     "RpcPartialRISCV64Begin", "RpcPartialRISCV64Jump", "RpcPartialX86_64Invoke0",
     "RpcPartialX86_64Invoke1", "RpcPartialX86_64Transfer",),
    ("RpcPartialARM64Invoke0", "RpcPartialARM64Invoke1", "RpcPartialARM64Transfer",
     "RpcPartialRISCV64Enter", "RpcPartialX86_64Copy", "RpcPartialX86_64DecodeField",
     "RpcPartialX86_64Digest", "RpcPartialX86_64Find", "RpcPartialX86_64ReserveCall",),
    ("RpcPartialARM64Copy", "RpcPartialARM64DecodeField", "RpcPartialARM64Digest",
     "RpcPartialARM64Find", "RpcPartialARM64ReserveCall", "RpcPartialRISCV64Restore",
     "RpcPartialRISCV64Scratch", "RpcPartialX86_64Prepare",),
    ("RpcPartialARM64Prepare", "RpcPartialRISCV64Branch0", "RpcPartialRISCV64Branch1",
     "RpcPartialRISCV64Branch2", "RpcPartialRISCV64Branch3", "RpcPartialRISCV64Branch4",
     "RpcPartialRISCV64Branch5", "RpcPartialRISCV64Byte", "RpcPartialRISCV64Capture",
     "RpcPartialRISCV64Delivery", "RpcPartialRISCV64Emit", "RpcPartialRISCV64Gate",
     "RpcPartialRISCV64Outcome", "RpcPartialRISCV64Read", "RpcPartialRISCV64Reserve",
     "RpcPartialRISCV64Shield", "RpcPartialRISCV64Stage", "RpcPartialRISCV64Tick",
     "RpcPartialX86_64Collect", "RpcPartialX86_64Pack",),
    ("RpcPartialARM64Collect", "RpcPartialARM64Pack", "RpcPartialRISCV64Invoke0",
     "RpcPartialRISCV64Invoke1", "RpcPartialRISCV64Transfer", "RpcPartialX86_64Decode",
     "RpcPartialX86_64Search", "RpcPartialX86_64Start",),
    ("RpcPartialARM64Decode", "RpcPartialARM64Search", "RpcPartialARM64Start",
     "RpcPartialRISCV64Copy", "RpcPartialRISCV64DecodeField", "RpcPartialRISCV64Digest",
     "RpcPartialRISCV64Find", "RpcPartialRISCV64ReserveCall", "RpcPartialX86_64Filter",),
    ("RpcPartialARM64Filter", "RpcPartialRISCV64Prepare", "RpcPartialX86_64Space",),
    ("RpcPartialARM64Space", "RpcPartialRISCV64Collect", "RpcPartialRISCV64Pack",
     "RpcPartialX86_64Write",),
    ("RpcPartialARM64Write", "RpcPartialRISCV64Decode", "RpcPartialRISCV64Search",
     "RpcPartialRISCV64Start", "RpcPartialX86_64Publish",),
    ("RpcPartialARM64Publish", "RpcPartialRISCV64Filter", "RpcPartialX86_64Complete",),
    ("RpcPartialARM64Complete", "RpcPartialRISCV64Space", "RpcPartialX86_64Unique",),
    ("RpcPartialARM64Unique", "RpcPartialRISCV64Write", "RpcPartialX86_64Pairs",),
    ("RpcPartialARM64Pairs", "RpcPartialRISCV64Publish", "RpcPartialX86_64Cost",),
    ("RpcPartialARM64Cost", "RpcPartialRISCV64Complete", "RpcPartialX86_64Bounds",),
    ("RpcPartialARM64Bounds", "RpcPartialRISCV64Unique", "RpcPartialX86_64Equal",),
    ("RpcPartialARM64Equal", "RpcPartialRISCV64Pairs",),
    ("RpcPartialRISCV64Cost",),
    ("RpcPartialRISCV64Bounds",),
    ("RpcPartialRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.RpcPartial" then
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
    if len(prior) != 12323:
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
        filename = f"RpcPartial{isa}Equal"
        prefix = f"Libp2p.RpcPartial.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="rpc-partial-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
