#!/usr/bin/env python3
"""Check the GossipSub peer scoring Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/score")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "73a885f11173321d2e4b8ec2e9bedb4a4749473e"
PRIOR_CANDIDATE = "0e95b8ce3c4613aa7d6102f202b51fbd79f32eb3"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Control", "BehaviourPenaltyRISCV64Decode", "BehaviourPenaltyRounding",
     "BehaviourPenaltyX86_64Steps", "DecayRISCV64Control", "DecayRISCV64Decode",
     "DecayRISCV64Expansion", "DecayRISCV64Numerics", "DecayRISCV64Shift", "DecayRounding",
     "GSAllocRISCV64Decode", "GSAllocReference", "GSPushFields", "GSPushRISCV64Decode",
     "GSRpcRISCV64Decode", "GSSendSubRISCV64Decode", "GossipOutReadyRISCV64Decode",
     "HeapFreeMetadata", "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique", "IdLessRISCV64Decode",
     "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxAddReduction", "IdxFindLayout",
     "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps",
     "IpCountARM64Steps", "IpCountRISCV64Decode", "IpCountRISCV64Interleavings", "IpCountX86_64Steps",
     "KeepOutboundPlan", "KeepOutboundRISCV64Decode", "KeepOutboundReference",
     "ListOutboundRISCV64Decode", "ListOutboundRISCV64Interleavings", "MplexEmitBounds",
     "MplexEmitMemory", "MsPutRISCV64Decode", "MsPutRISCV64Interleavings", "MsPutReference",
     "MsPutX86_64Steps", "MuxRstRISCV64Decode", "OnStreamCloseRISCV64Decode",
     "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference", "OnStreamCloseX86_64Steps",
     "PeerConnsRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerOtherX86_64Steps", "PeerReleaseReference", "QEventRISCV64Decode",
     "QEventRISCV64Interleavings", "QFinRISCV64Decode", "QStreamOfRISCV64Decode",
     "QStreamOfRISCV64Interleavings", "RISCV64FFlags", "RandomBlockReference",
     "ScoreDeliveryReference", "ScoreInvalidRISCV64Decode", "ScoreInvalidReference",
     "ScoreMeshLeaveRISCV64Decode0", "ScoreMeshLeaveRISCV64Decode1", "ScoreMeshLeaveRISCV64Decode2",
     "ScoreMeshLeaveRISCV64Decode3", "ScoreMeshLeaveRISCV64Decode4", "ScoreMeshLeaveRISCV64Decode5",
     "ScoreMeshLeaveRISCV64Decode6", "ScoreMeshLeaveRISCV64Decode7", "ScoreMeshLeaveRISCV64Decode8",
     "ScoreMeshLeaveRISCV64Decode9", "ShellClockX86_64Arithmetic", "ShellClockX86_64LinuxEffect",
     "ShellLayoutReference", "ShuffleOrder", "StreamResetRISCV64Decode", "YamuxEmitRISCV64DecodeISA",
     "YamuxEmitRISCV64Layout",),
    ("BehaviourPenaltyRISCV64Fetch", "BehaviourPenaltyRISCV64Jam", "BehaviourPenaltyRISCV64Normalize",
     "BehaviourPenaltyRISCV64PublicTrace", "BehaviourPenaltyRISCV64SumNormalize",
     "BehaviourPenaltyUnits", "ChunkTakeX86_64Effects", "DecayARM64Rounding", "DecayRISCV64Fetch",
     "DecayRISCV64Retire", "DecayRISCV64Tininess", "DecayX86_64Rounding", "GSAllocRISCV64Fetch",
     "GSAllocRISCV64Unique", "GSAllocX86_64Effects", "GSPushRISCV64Fetch", "GSPushRISCV64Unique",
     "GSRpcRISCV64Fetch", "GSSendSubRISCV64Fetch", "GossipOutReadyRISCV64Fetch", "HeapFreeFields",
     "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxDelReference",
     "IdxDelX86_64Effects", "IdxFindBounds", "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps",
     "IdxFindX86_64Locality", "IdxFindX86_64Segments", "IpCountARM64Schedule", "IpCountARM64Segments",
     "IpCountRISCV64Fetch", "IpCountRISCV64Steps", "IpCountX86_64Slice", "KeepOutboundCursor",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "McSentX86_64Steps", "MplexEmitSchedule",
     "MplexEmitX86_64Agree", "MplexEmitX86_64Effects", "MsPutRISCV64Fetch", "MsPutRISCV64Steps",
     "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps",
     "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch",
     "RandomBlockPack", "ScoreDeliveryX86_64Steps", "ScoreInvalidRISCV64Fetch",
     "ScoreInvalidRISCV64Unique", "ScoreMeshLeaveRISCV64Decode", "ScoreMeshLeaveX86_64Steps",
     "SeenFindReference", "ShellLayoutARM64Steps", "StreamQueueX86_64Effects",
     "StreamResetRISCV64Fetch", "StreamResetRISCV64Unique", "YamuxEmitRISCV64Fetch",
     "YamuxEmitRISCV64Retire",),
    ("BehaviourPenaltyARM64Conversion", "BehaviourPenaltyARM64Dyadic",
     "BehaviourPenaltyRISCV64AlignmentMath", "BehaviourPenaltyRISCV64CountRound",
     "BehaviourPenaltyRISCV64Finish", "BehaviourPenaltyRISCV64Retire", "ChunkTakeX86_64Steps",
     "DecayRISCV64Boundary", "DecayRISCV64Scalar", "DecayX86_64Encoding", "GSAllocX86_64Part0",
     "GSAllocX86_64Part1", "GSAllocX86_64Part2", "HeapFreeWords", "HeapFreeX86_64Effect",
     "IdLessRISCV64Boundary", "IdxDelBounds", "IdxDelX86_64Part0", "IdxDelX86_64Part1",
     "IdxDelX86_64Part2", "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop",
     "IdxFindX86_64Schedule", "IpCountARM64Loop", "IpCountRISCV64RAM", "IpCountX86_64Segments",
     "KeepOutboundWalk", "ListOutboundRISCV64Boundary", "ListOutboundRISCV64Steps",
     "MplexEmitCompose", "MplexEmitReceipts", "MplexEmitX86_64Reserve", "MplexEmitX86_64Step0",
     "MplexEmitX86_64Step112", "MplexEmitX86_64Step128", "MplexEmitX86_64Step144",
     "MplexEmitX86_64Step16", "MplexEmitX86_64Step160", "MplexEmitX86_64Step32",
     "MplexEmitX86_64Step48", "MplexEmitX86_64Step64", "MplexEmitX86_64Step80",
     "MplexEmitX86_64Step96", "MsPutRISCV64RAM", "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps",
     "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready",
     "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "RandomBlockMaterial",
     "ScoreDeliveryX86_64Segments", "ScoreInvalidRISCV64Deterministic", "ScoreMeshLeaveRISCV64Fetch",
     "ScoreMeshLeaveX86_64Segments", "StreamQueueX86_64Steps", "YamuxEmitRISCV64Decode",),
    ("BehaviourPenaltyARM64AddAlignment", "BehaviourPenaltyARM64Sticky",
     "BehaviourPenaltyRISCV64CountPath", "BehaviourPenaltyRISCV64RoundLeaf",
     "BehaviourPenaltyRISCV64Scalar", "BehaviourPenaltyX86_64Conversion", "ChunkTakeX86_64Segments",
     "DecayRISCV64Fields", "DecayRISCV64Public", "DecayRISCV64Registers", "DecayRISCV64Segments",
     "DecayRISCV64Threshold", "GSAllocRISCV64Boundary", "GSAllocWords", "GSAllocX86_64Steps",
     "GSPushRISCV64Boundary", "GSRpcRISCV64Boundary", "GSSendSubRISCV64Boundary",
     "GossipOutReadyRISCV64Boundary", "HeapFreeRISCV64Boundary", "HeapFreeX86_64Steps0",
     "HeapFreeX86_64Steps1", "HeapFreeX86_64Steps2", "IdLessRISCV64Support", "IdxDelX86_64Length",
     "IdxDelX86_64Steps", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "IpCountARM64",
     "IpCountRISCV64Boundary", "IpCountX86_64Locality", "IpCountX86_64Loop", "KeepOutboundSearch",
     "ListOutboundRISCV64", "MplexEmitMove", "MplexEmitX86_64Group0", "MplexEmitX86_64Group112",
     "MplexEmitX86_64Group128", "MplexEmitX86_64Group144", "MplexEmitX86_64Group16",
     "MplexEmitX86_64Group160", "MplexEmitX86_64Group32", "MplexEmitX86_64Group48",
     "MplexEmitX86_64Group64", "MplexEmitX86_64Group80", "MplexEmitX86_64Group96",
     "MplexEmitX86_64Transfer", "MsPutRISCV64Boundary", "OnStreamCloseARM64Frame",
     "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QFinRISCV64Boundary", "QStreamOfRISCV64Support", "RandomBlockGeometry",
     "ScoreInvalidRISCV64Boundary", "ScoreMeshLeaveRISCV64Round", "SeenFindTransport",
     "StreamQueueX86_64Segments", "StreamResetFields", "StreamResetRISCV64Boundary",
     "YamuxEmitRISCV64Boundary",),
    ("BehaviourPenaltyARM64Far", "BehaviourPenaltyRISCV64AlignWord",
     "BehaviourPenaltyRISCV64Arithmetic", "BehaviourPenaltyRISCV64Boundary",
     "BehaviourPenaltyRISCV64Registers", "BehaviourPenaltyX86_64AddRound", "ChunkTakeFields",
     "DecayRISCV64Normalize", "DecayRISCV64Refine", "DecayRISCV64RoundBits", "DecayRISCV64Scan",
     "DecayRISCV64Special", "GSAllocRISCV64Safe", "GSAllocX86_64Segments", "GSRpcWords",
     "HeapFreeX86_64Steps", "IdxDelX86_64Segments", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse",
     "IpCountARM64Trace", "IpCountRISCV64Locality", "IpCountX86_64Call", "IpCountX86_64Schedule",
     "KeepOutboundLoops", "KeepOutboundRISCV64Boundary", "MplexEmitX86_64Steps",
     "MsPutRISCV64Locality", "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality",
     "PeerReleaseARM64Loop", "RandomBlockBounds", "StreamQueueReference", "StreamResetView",),
    ("BehaviourPenaltyARM64Add", "BehaviourPenaltyRISCV64AlignPath", "BehaviourPenaltyRISCV64Refine",
     "BehaviourPenaltyRISCV64RoundedPath", "BehaviourPenaltyX86_64AddAlign", "DecayRISCV64Finite",
     "DecayRISCV64Quantum", "DecayRISCV64Schedule", "GSRpcEdits", "GSRpcLimits",
     "HeapFreeX86_64Segments", "IdxFindRISCV64Path", "IdxFindX86_64Call", "IpCountARM64Equal",
     "IpCountRISCV64Path", "IpCountX86_64Equal", "KeepOutboundRISCV64Scalar",
     "KeepOutboundSimulation", "MplexEmitFits", "MplexEmitX86_64Segments", "MsPutRISCV64Path",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "RandomBlockLocals", "StreamResetTrailer",),
    ("BehaviourPenaltyRISCV64Fields", "BehaviourPenaltyRISCV64FinitePath",
     "BehaviourPenaltyRISCV64Schedule", "BehaviourPenaltyRISCV64Sort", "BehaviourPenaltyX86_64Add",
     "DecayRISCV64Discard", "DecayRISCV64Invariants", "GSSendExtWords", "GSSendSubWords",
     "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar", "IdxFindX86_64Equal",
     "IpCountRISCV64Observations", "KeepOutboundRISCV64Steps", "MsPutRISCV64Observations",
     "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar",
     "PeerReleaseARM64Equal", "RandomBelowGeometry", "ScoreDeliveryARM64Number",),
    ("BehaviourPenaltyRISCV64Entry", "BehaviourPenaltyRISCV64FiniteReference",
     "BehaviourPenaltyRISCV64Invariants", "DecayRISCV64Loads", "DecayRISCV64Pack", "DecayRISCV64Tail",
     "GSSendSubSpan", "GossipOutReadyReference", "IdxFindRISCV64Ops", "IpCountRISCV64Setup",
     "KeepOutboundRISCV64Access", "MsPutRISCV64Branches", "MsPutRISCV64Ops",
     "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory", "RandomBelowFrame",
     "ScoreDeliveryARM64Min", "ScoreDeliveryX86_64Number", "ScoreMeshLeaveRISCV64Align",),
    ("BehaviourPenaltyRISCV64Loads", "BehaviourPenaltyRISCV64Numeric", "BehaviourPenaltyRISCV64Tail",
     "DecayRISCV64Middle", "DecayRISCV64RoundMath", "GSAllocRISCV64Memory", "GSPushRISCV64Memory",
     "GSRpcRISCV64Memory", "GSSendSubRISCV64Memory", "GossipOutReadyRISCV64Memory",
     "HeapFreeRISCV64Memory", "IdxDelX86_64Memory", "IpCountRISCV64Iteration",
     "KeepOutboundRISCV64Memory", "MsPutRISCV64Store", "OnStreamCloseRISCV64Return",
     "PeerEvictX86_64Setup", "QFinRISCV64Ops", "ScoreDeliveryX86_64Found", "ScoreDeliveryX86_64Min",
     "ScoreInvalidRISCV64Ops", "ScoreMeshLeaveRISCV64Finite", "ScoreRejectedRISCV64CounterTail",
     "ShuffleGeometry", "StreamResetRISCV64Memory", "YamuxEmitRISCV64Memory",),
    ("BehaviourPenaltyRISCV64Middle", "DecayRISCV64Nonzero", "GSAllocRISCV64Ops",
     "GSAllocX86_64Memory", "GSPushRISCV64Ops", "GSRpcRISCV64Ops", "GSSendSubRISCV64Ops",
     "GossipOutReadyRISCV64Ops", "HeapFreeRISCV64Ops", "HeapFreeX86_64Memory", "IdxDelX86_64Frame",
     "IpCountRISCV64Return", "KeepOutboundRISCV64BranchOps", "KeepOutboundRISCV64Move",
     "KeepOutboundRISCV64Spill", "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops",
     "ScoreDeliveryX86_64Memory", "ScoreInvalidRISCV64Recorded", "ScoreMeshLeaveRISCV64Flow",
     "StreamResetRISCV64Ops", "YamuxEmitRISCV64Ops",),
    ("BehaviourPenaltyRISCV64Call", "DecayRISCV64Call", "GSAllocRISCV64Recorded", "GSAllocX86_64Back",
     "GSAllocX86_64Safe", "GSPushRISCV64Recorded", "GSRpcRISCV64Recorded", "GSSendSubRISCV64Recorded",
     "GossipOutReadyRISCV64Recorded", "HeapFreeRISCV64Recorded", "HeapFreeX86_64Begin0",
     "HeapFreeX86_64Begin1", "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1", "HeapFreeX86_64Leave",
     "HeapFreeX86_64Parts", "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1", "HeapFreeX86_64Setup",
     "HeapFreeX86_64Top0", "HeapFreeX86_64Top1", "IdxDelX86_64Init", "IdxDelX86_64Rounds",
     "IpCountRISCV64Scan", "KeepOutboundRISCV64Saved", "MsPutRISCV64Loop",
     "ScoreInvalidRISCV64Branch", "ScoreMeshLeaveRISCV64HiddenSteps", "ScoreMeshLeaveRISCV64NanSteps",
     "ScoreMeshLeaveRISCV64PackSteps", "ScoreMeshLeaveRISCV64ShiftSteps",
     "ScoreMeshLeaveRISCV64SplitSteps", "ScoreMeshLeaveRISCV64SumSteps",
     "ScoreRejectedRISCV64CounterCall", "StreamResetRISCV64Recorded",),
    ("BehaviourPenaltyRISCV64Equal", "DecayRISCV64Equal", "GSAllocRISCV64Branch",
     "GSAllocX86_64Advance", "GSAllocX86_64Exhausted", "GSAllocX86_64Finish", "GSAllocX86_64Grow",
     "GSAllocX86_64Init", "GSAllocX86_64Ready", "GSAllocX86_64Split", "GSAllocX86_64Start",
     "GSAllocX86_64Take", "GSAllocX86_64TakeNext", "GSAllocX86_64Toolarge", "HeapFreeRISCV64Branch",
     "HeapFreeRISCV64Scalar", "HeapFreeX86_64Detach00", "HeapFreeX86_64Detach01",
     "HeapFreeX86_64Detach10", "HeapFreeX86_64Detach11", "HeapFreeX86_64Promote", "IdxDelX86_64Bytes",
     "IpCountRISCV64Loop", "KeepOutboundRISCV64Data", "MsPutRISCV64Setup",
     "ScoreMeshLeaveRISCV64Pack", "ScoreMeshLeaveRISCV64Shift", "StreamResetRISCV64Branch",),
    ("GSAllocX86_64Equal", "HeapFreeRISCV64Loop", "HeapFreeX86_64Walk", "IdxDelX86_64Hash",
     "IpCountRISCV64Call", "KeepOutboundRISCV64Restore", "MsPutRISCV64Call",
     "ScoreDecayRISCV64RegisterFile", "ScoreMeshLeaveRISCV64Normalize",),
    ("HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0",
     "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01",
     "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0",
     "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1",
     "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1",
     "HeapFreeX86_64Equal", "IdxDelX86_64Start", "IpCountRISCV64Equal", "KeepOutboundRISCV64Return",
     "MsPutRISCV64Equal", "ScoreMeshLeaveRISCV64Arithmetic",),
    ("ChunkTakeX86_64Memory", "GSAllocRISCV64Ready", "HeapFreeRISCV64Walk", "IdxDelX86_64Probe",
     "KeepOutboundRISCV64Control", "ScoreMeshLeaveRISCV64Unpack",),
    ("ChunkTakeX86_64Setup", "GSAllocRISCV64Control", "HeapFreeRISCV64Finish", "IdxDelX86_64Occupied",
     "KeepOutboundRISCV64Branch", "ScoreMeshLeaveRISCV64Nan",),
    ("ChunkTakeX86_64Call", "GSAllocRISCV64Frame", "HeapFreeRISCV64Safety", "IdxDelX86_64Finish",
     "IdxDelX86_64Jumps", "KeepOutboundRISCV64LoopState", "ScoreMeshLeaveRISCV64Add",),
    ("ChunkTakeX86_64Restore", "GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted",
     "GSAllocRISCV64Finish", "GSAllocRISCV64Grow", "GSAllocRISCV64Init", "GSAllocRISCV64Large",
     "GSAllocRISCV64Select", "GSAllocRISCV64Split", "GSAllocRISCV64Start", "GSAllocRISCV64Take",
     "GSAllocRISCV64TakeNext", "HeapFreeRISCV64Equal", "IdxDelX86_64Advance",
     "KeepOutboundRISCV64CellOps",),
    ("ChunkTakeX86_64Held", "GSAllocRISCV64Equal", "GSPushRISCV64Frame", "IdxDelX86_64Move",
     "ScoreInvalidRISCV64Finish", "StreamResetRISCV64Frame",),
    ("ChunkTakeX86_64Start", "GSPushRISCV64Finish", "GSPushRISCV64Transfer", "GSRpcRISCV64Frame",
     "GSRpcRISCV64Unique", "IdxDelX86_64Sides", "ScoreInvalidRISCV64Absent",
     "ScoreInvalidRISCV64Disabled", "ScoreInvalidRISCV64Empty", "ScoreInvalidRISCV64Found",
     "StreamResetRISCV64Setup",),
    ("ChunkTakeX86_64Copy", "GSPushRISCV64Nested", "GSRpcRISCV64Control", "GSRpcRISCV64Delta",
     "GSRpcRISCV64Transfer", "IdxDelX86_64Choose", "ScoreInvalidRISCV64Safe",
     "ScoreRejectedRISCV64CounterAbsent", "ScoreRejectedRISCV64CounterDisabled",
     "ScoreRejectedRISCV64CounterEmpty", "StreamResetRISCV64Transfer",),
    ("ChunkTakeX86_64Loop", "GSPushRISCV64Control", "GSRpcRISCV64Byte", "GSRpcRISCV64Spills",
     "IdxDelX86_64Traverse", "ScoreInvalidRISCV64Equal", "StreamResetRISCV64Test",),
    ("ChunkTakeX86_64Book", "GSPushRISCV64Read", "GSRpcRISCV64Nested", "GSRpcRISCV64Read",
     "GSRpcRISCV64Shifts", "IdxDelX86_64Verify", "ScoreRejectedRISCV64CounterSkip",
     "StreamResetRISCV64Enter", "StreamResetRISCV64Finish",),
    ("ChunkTakeX86_64Partial", "ChunkTakeX86_64Release", "GSPushRISCV64Tag", "GSRpcRISCV64Held",
     "IdxDelX86_64Equal", "ScoreRejectedRISCV64Counter", "StreamResetRISCV64Nested",
     "StreamResetRISCV64Trailer",),
    ("ChunkTakeX86_64Equal", "GSPushRISCV64Peer", "GSRpcRISCV64Check", "GSRpcRISCV64Finish",
     "GSRpcRISCV64Inner", "GSRpcRISCV64Key", "GSRpcRISCV64Lengths", "GSRpcRISCV64Outer",
     "GSRpcRISCV64Reserve", "GSRpcRISCV64Start", "ScoreMeshLeaveRISCV64Boundary",
     "StreamQueueX86_64Memory", "StreamResetRISCV64Call", "StreamResetRISCV64Exit",),
    ("GSPushRISCV64Size", "GSRpcRISCV64Before", "GSRpcRISCV64Emit", "MplexEmitX86_64Deterministic",
     "ScoreMeshLeaveRISCV64Memory", "StreamResetRISCV64Equal",),
    ("GSPushRISCV64Gates", "GSRpcRISCV64Phase", "MplexEmitX86_64Invoke", "ScoreMeshLeaveRISCV64Ops",
     "YamuxEmitRISCV64Frame",),
    ("GSPushRISCV64Chunk", "GSPushRISCV64Release", "GSRpcRISCV64Safety", "MplexEmitX86_64Space",
     "ScoreMeshLeaveRISCV64Recorded", "YamuxEmitRISCV64Control",),
    ("GSPushRISCV64Attach", "GSRpcRISCV64Equal", "MplexEmitX86_64Applied", "MplexEmitX86_64Receipt",
     "ScoreMeshLeaveRISCV64Branch", "ScoreMeshLeaveRISCV64Frame", "YamuxEmitRISCV64Link",),
    ("GSPushRISCV64Call", "MplexEmitX86_64Bridge", "ScoreMeshLeaveRISCV64Delta",
     "ScoreMeshLeaveRISCV64Window",),
    ("GSPushRISCV64Safety", "MplexEmitX86_64Storage", "ScoreMeshLeaveRISCV64CSR",
     "ScoreMeshLeaveRISCV64Retire", "ScoreMeshLeaveRISCV64Transfer",),
    ("GSPushRISCV64Equal", "MplexEmitX86_64Spills", "ScoreMeshLeaveRISCV64Child",
     "ScoreMeshLeaveRISCV64Moves",),
    ("GSSendSubRISCV64Frame", "GSSendSubRISCV64Unique", "MplexEmitX86_64Invariant",
     "ScoreMeshLeaveRISCV64Walk",),
    ("GSSendSubRISCV64Control", "GSSendSubRISCV64Delta", "MplexEmitX86_64Carry",
     "ScoreMeshLeaveRISCV64Stage",),
    ("GSSendSubRISCV64Byte", "GSSendSubRISCV64Spills", "GSSendSubRISCV64Transfer",
     "GossipOutReadyRISCV64Delta", "MplexEmitX86_64Observations", "ScoreMeshLeaveRISCV64Compare",),
    ("GSSendSubRISCV64Nested", "GSSendSubRISCV64Shifts", "MplexEmitX86_64Flags",),
    ("GSSendSubRISCV64Congruence", "ScoreMeshLeaveX86_64Memory",),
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
)
EXPECTED = (
    ("Models/BehaviourPenaltyARM64", "Models/BehaviourPenaltyX86_64", "Models/DecayImage",
     "Models/HandleX86_64", "Models/IdxFindRISCV64", "Models/IpCountRISCV64",
     "Models/MplexHeaderX86_64", "Models/MsPutRISCV64", "Models/MuxRstRISCV64",
     "Models/OnStreamCloseRISCV64", "Models/ParamsRISCV64", "Models/PeerConnsRISCV64",
     "Models/PeerIdxRISCV64", "Models/PeerReleaseRISCV64", "Models/PeerTopicAtRISCV64",
     "Models/QStreamOfRISCV64", "Models/RISCV64FFlags", "Models/TopicTidyRISCV64",
     "Models/VarintGetX86_64", "Models/VarintPutARM64", "Models/YamuxHeaderRISCV64Call",
     "Reference/AppStream", "Reference/BehaviourPenalty", "Reference/Decay", "Reference/GsReady",
     "Reference/Hash", "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd",
     "Reference/IpCount", "Reference/KeepOutbound", "Reference/McArgs", "Reference/McSent",
     "Reference/MplexHeader", "Reference/MsPut", "Reference/MuxRst", "Reference/PBSize",
     "Reference/PeerIdx", "Reference/PeerOther", "Reference/PeerRelease", "Reference/PeerTopicAt",
     "Reference/QStreamBind", "Reference/RandomBlock", "Reference/SeenArgs", "Reference/ShellClock",
     "Reference/ShellEvent", "Reference/ShellLayout", "Reference/TopicAt", "Reference/TopicTidy",
     "Reference/VarintGet", "Requirements/VarintPutX86_64",),
    ("Models/BehaviourPenaltyRISCV64", "Models/DecayRISCV64", "Models/IdxAddARM64",
     "Models/IpCountARM64", "Models/IpCountRISCV64Contract", "Models/IpCountX86_64",
     "Models/McSentX86_64", "Models/MplexHeaderARM64", "Models/MsPutX86_64",
     "Models/MuxRstRISCV64RAM", "Models/PeerIdxARM64", "Models/PeerIdxX86_64",
     "Models/PeerOtherX86_64", "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64",
     "Models/PeerTopicAtARM64", "Models/PeerTopicAtX86_64", "Models/RandomBlockPack",
     "Models/ShellClockX86_64Linux", "Models/VarintGet", "Models/YamuxHeaderRISCV64Trace",
     "Proofs/HandleX86_64Steps", "Proofs/MplexHeader", "Proofs/ParamsRISCV64Decode",
     "Proofs/PeerIdxRISCV64Decode", "Proofs/PeerIdxReference", "Proofs/PeerTopicAtRISCV64Decode",
     "Proofs/TopicTidyRISCV64Decode", "Proofs/VarintGetReference", "Reference/ChunkTake",
     "Reference/GSAlloc", "Reference/GSPush", "Reference/IdxFind", "Reference/OnStreamClose",
     "Reference/Params", "Reference/PeerEvict", "Reference/QStreamOf", "Reference/RandomBelow",
     "Reference/StreamRemoteFin", "Reference/StreamReset", "Reference/TopicFind",
     "Requirements/BehaviourPenaltyARM64", "Requirements/BehaviourPenaltyX86_64",
     "Requirements/HeapFree", "Requirements/IdLessRISCV64", "Requirements/PeerIdxRISCV64",
     "Requirements/PeerTopicAtRISCV64",),
    ("Models/BehaviourPenaltyRISCV64Scalar", "Models/DecayRISCV64Scalar", "Models/HeapFreeARM64",
     "Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract",
     "Models/IdxFindX86_64", "Models/IpCountARM64Contract", "Models/IpCountRISCV64Schedule",
     "Models/IpCountX86_64Contract", "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/ParamsARM64", "Models/ParamsX86_64", "Models/PeerIdxRISCV64Schedule",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/PeerTopicAtRISCV64Schedule",
     "Models/RandomBlockMaterial", "Models/TopicFindX86_64", "Proofs/MplexHeaderX86_64",
     "Proofs/ParamsRISCV64Fetch", "Proofs/PeerIdxRISCV64Fetch", "Proofs/PeerTopicAtRISCV64Fetch",
     "Proofs/TopicTidyRISCV64Steps", "Proofs/VarintGetLoop", "Reference/IdxDel",
     "Reference/MplexEmit", "Reference/QFin", "Reference/ScoreDelivery", "Reference/ScoreInvalid",
     "Reference/ScoreMeshLeave", "Reference/SeenFind", "Reference/Shuffle", "Reference/StreamQueue",
     "Reference/YamuxEmit", "Requirements/BehaviourPenaltyARM64Equal",
     "Requirements/BehaviourPenaltyX86_64Equal", "Requirements/ChunkTake", "Requirements/GSAlloc",
     "Requirements/GSPush", "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstRISCV64",
     "Requirements/ParamsRISCV64", "Requirements/PeerIdxARM64", "Requirements/PeerIdxX86_64",
     "Requirements/PeerTopicAtARM64", "Requirements/PeerTopicAtX86_64",
     "Requirements/QStreamOfRISCV64", "Requirements/StreamRemoteFin", "Requirements/StreamReset",
     "Requirements/YamuxHeaderRISCV64Equal",),
    ("Models/ChunkTakeRISCV64", "Models/GSAllocRISCV64", "Models/GSPushRISCV64",
     "Models/HeapFreeRISCV64", "Models/HeapFreeX86_64", "Models/IdxDelX86_64",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/ParamsRISCV64Schedule",
     "Models/PeerEvictARM64", "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64",
     "Models/QFinRISCV64", "Models/QStreamOfRISCV64Schedule", "Models/RandomBlockGeometry",
     "Models/ScoreInvalidRISCV64", "Models/ScoreMeshLeaveRISCV64", "Models/StreamResetRISCV64",
     "Models/TopicFindX86_64Contract", "Proofs/MplexHeaderX86_64Concurrency",
     "Proofs/ParamsRISCV64Boundary", "Proofs/ParamsRISCV64Steps", "Proofs/PeerIdxARM64",
     "Proofs/PeerIdxRISCV64Boundary", "Proofs/PeerIdxRISCV64Interleavings",
     "Proofs/PeerIdxRISCV64Steps", "Proofs/PeerIdxX86_64Steps", "Proofs/PeerTopicAtARM64",
     "Proofs/PeerTopicAtRISCV64Boundary", "Proofs/PeerTopicAtRISCV64Interleavings",
     "Proofs/PeerTopicAtRISCV64Steps", "Proofs/PeerTopicAtX86_64Steps", "Proofs/VarintGetX86_64",
     "Reference/PBVarint", "Reference/PeerScore", "Requirements/BehaviourPenaltyRISCV64",
     "Requirements/DecayRISCV64", "Requirements/IdxDel", "Requirements/IpCountARM64Equal",
     "Requirements/IpCountRISCV64Equal", "Requirements/IpCountX86_64Equal",
     "Requirements/KeepOutboundRISCV64Access", "Requirements/MplexEmit", "Requirements/ParamsARM64",
     "Requirements/ParamsX86_64", "Requirements/PeerIdxARM64Equal",
     "Requirements/PeerIdxRISCV64Equal", "Requirements/PeerIdxX86_64Equal",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/PeerTopicAtARM64Equal", "Requirements/PeerTopicAtRISCV64Equal",
     "Requirements/PeerTopicAtX86_64Equal", "Requirements/QFinNotify", "Requirements/ScoreDelivery",
     "Requirements/ScoreInvalid", "Requirements/ScoreMeshLeave", "Requirements/StreamQueue",
     "Requirements/YamuxEmit",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Models/PeerScoreRISCV64", "Models/PeerScoreRISCV64Binary64",
     "Models/RandomBlockBounds", "Models/TopicGetScanX86_64", "Proofs/ParamsARM64",
     "Proofs/ParamsRISCV64Interleavings", "Proofs/ParamsX86_64Steps",
     "Proofs/PeerIdxARM64Concurrency", "Proofs/PeerIdxRISCV64", "Proofs/PeerIdxX86_64",
     "Proofs/PeerTopicAtARM64Concurrency", "Proofs/PeerTopicAtRISCV64", "Proofs/PeerTopicAtX86_64",
     "Proofs/VarintGetX86_64Replay", "Reference/PBHead",
     "Requirements/BehaviourPenaltyRISCV64Execution", "Requirements/DecayRISCV64Equal",
     "Requirements/IdxFindX86_64Equal", "Requirements/MplexEmitPrefix",
     "Requirements/MplexHeaderX86_64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/ParamsARM64Equal",
     "Requirements/ParamsRISCV64Equal", "Requirements/ParamsX86_64Equal", "Requirements/PeerScore",
     "Requirements/QFin", "Requirements/YamuxEmitPrefix",),
    ("Models/ChunkTakeX86_64", "Models/GSAllocX86_64", "Models/HeapFreeARM64Path",
     "Models/HeapFreeRISCV64Path", "Models/PeerScoreARM64", "Models/PeerScoreRISCV64Execution",
     "Models/PeerScoreX86_64", "Models/RandomBelowGeometry", "Models/ScoreDeliveryARM64",
     "Models/ScoreDeliveryX86_64", "Models/ScoreMeshLeaveARM64", "Models/ScoreMeshLeaveX86_64",
     "Models/StreamQueueX86_64", "Models/StreamResetARM64", "Models/StreamResetX86_64",
     "Models/TopicGetScanX86_64Contract", "Proofs/MplexHeaderX86_64Equal",
     "Proofs/ParamsARM64Concurrency", "Proofs/ParamsRISCV64", "Proofs/ParamsX86_64",
     "Proofs/ParamsX86_64Concurrency", "Proofs/PeerIdxARM64Equal", "Proofs/PeerIdxRISCV64Equal",
     "Proofs/PeerIdxX86_64Concurrency", "Proofs/PeerTopicAtARM64Equal",
     "Proofs/PeerTopicAtRISCV64Equal", "Proofs/PeerTopicAtX86_64Concurrency",
     "Proofs/VarintGetX86_64Terminal", "Reference/GSRpc", "Reference/PBBytes",
     "Requirements/BehaviourPenaltyRISCV64Equal", "Requirements/HeapFreeX86_64Equal",
     "Requirements/MplexEmitMemory", "Requirements/YamuxEmitMemory",),
    ("Models/ChunkTakeRISCV64Contract", "Models/ChunkTakeX86_64Contract",
     "Models/GSAllocRISCV64Contract", "Models/GSPushRISCV64Contract", "Models/GSRpcRISCV64",
     "Models/PBBytesX86_64", "Models/PeerScoreARM64Contract", "Models/PeerScoreRISCV64Entry",
     "Models/QFinNotifyRISCV64Contract", "Models/RandomBelowBounds",
     "Models/ScoreInvalidRISCV64Contract", "Models/ShuffleGeometry",
     "Models/StreamResetARM64Contract", "Models/StreamResetRISCV64Contract",
     "Models/StreamResetX86_64Contract", "Proofs/ParamsARM64Equal", "Proofs/ParamsRISCV64Equal",
     "Proofs/ParamsX86_64Equal", "Proofs/PeerIdxX86_64Equal", "Proofs/PeerTopicAtX86_64Equal",
     "Reference/GSSendExt", "Reference/GSSendSub", "Requirements/GSRpc",
     "Requirements/HeapFreeRISCV64Equal", "Requirements/MplexEmitCalls", "Requirements/PBBytes",
     "Requirements/YamuxEmitCalls",),
    ("Models/GSAllocX86_64Contract", "Models/GSRpcRISCV64Contract", "Models/GSSendExtRISCV64",
     "Models/GSSendSubRISCV64", "Models/IdxDelX86_64Contract", "Models/PBBytesX86_64Contract",
     "Models/PeerScoreRISCV64Calls", "Models/PeerScoreX86_64Contract", "Models/QFinRISCV64Contract",
     "Models/ScoreDeliveryARM64Contract", "Models/ScoreDeliveryX86_64Contract",
     "Models/ScoreMeshLeaveARM64Contract", "Models/ScoreMeshLeaveX86_64Contract",
     "Reference/GossipOutReady", "Requirements/ChunkTakeRISCV64Equal",
     "Requirements/ChunkTakeX86_64Equal", "Requirements/GSAllocRISCV64Equal",
     "Requirements/GSPushRISCV64Equal", "Requirements/GSSendExt", "Requirements/GSSendSub",
     "Requirements/MplexEmitReceipts", "Requirements/ScoreInvalidRISCV64Equal",
     "Requirements/StreamResetRISCV64Equal", "Requirements/YamuxEmitReceipts",),
    ("Models/GSSendExtRISCV64Contract", "Models/GSSendSubRISCV64Contract",
     "Models/GossipOutReadyRISCV64", "Models/IdxDelX86_64Schedule", "Models/MplexEmitX86_64",
     "Models/PeerScoreARM64Entry", "Models/PeerScoreRISCV64ABI", "Models/PeerScoreX86_64Entry",
     "Models/ScoreMeshLeaveRISCV64Contract", "Models/YamuxEmitRISCV64",
     "Requirements/GSAllocX86_64Equal", "Requirements/GSRpcRISCV64Equal",
     "Requirements/GossipOutReady", "Requirements/MplexEmitBoundary",
     "Requirements/PBBytesX86_64Equal", "Requirements/YamuxEmitBoundary",),
    ("Models/MplexEmitX86_64Segments", "Models/PeerScoreARM64Calls", "Models/PeerScoreX86_64Calls",
     "Models/StreamQueueX86_64Contract", "Models/YamuxEmitRISCV64Trace",
     "Requirements/GSSendExtRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",
     "Requirements/IdxDelX86_64Equal", "Requirements/PeerScoreRISCV64Access",),
    ("Models/GossipOutReadyRISCV64Contract", "Models/MplexEmitX86_64Trace",
     "Models/PeerScoreARM64ABI", "Models/PeerScoreX86_64ABI", "Models/StreamQueueX86_64Schedule",
     "Models/YamuxEmitRISCV64Memory", "Requirements/PeerScoreRISCV64Equal",),
    ("Models/MplexEmitX86_64Memory", "Models/YamuxEmitRISCV64Calls",
     "Requirements/PeerScoreARM64Access", "Requirements/PeerScoreX86_64Access",
     "Requirements/StreamQueueX86_64Equal",),
    ("Models/MplexEmitX86_64Calls", "Models/YamuxEmitRISCV64Space",
     "Requirements/PeerScoreARM64Equal", "Requirements/PeerScoreX86_64Equal",),
    ("Models/MplexEmitX86_64Space", "Models/YamuxEmitRISCV64Loan",),
    ("Models/MplexEmitX86_64Loan", "Models/YamuxEmitRISCV64Contract",),
    ("Models/MplexEmitX86_64Contract",),
)
SUBMISSION = (
    ("PeerScoreARM64Scalar", "PeerScoreARM64Unique", "PeerScoreGeometry", "PeerScoreRISCV64Bank",
     "PeerScoreRISCV64Decode0", "PeerScoreRISCV64Decode1", "PeerScoreRISCV64Decode2",
     "PeerScoreRISCV64Decode3", "PeerScoreRISCV64Decode4", "PeerScoreRISCV64Decode5",
     "PeerScoreRISCV64Decode6", "PeerScoreRISCV64Decode7", "PeerScoreRISCV64Decode8",
     "PeerScoreRISCV64Points", "PeerScoreRISCV64Retire", "PeerScoreRISCV64Status",
     "PeerScoreX86_64Effects",),
    ("PeerScoreARM64StepsPart0", "PeerScoreARM64StepsPart1", "PeerScoreARM64StepsPart2",
     "PeerScoreARM64StepsPart3", "PeerScoreRISCV64Arithmetic", "PeerScoreRISCV64Chain",
     "PeerScoreRISCV64KeepSite", "PeerScoreRISCV64Steps", "PeerScoreX86_64Scalar",),
    ("PeerScoreARM64Steps", "PeerScoreRISCV64Fetch", "PeerScoreRISCV64Preserved",
     "PeerScoreRISCV64Transfer", "PeerScoreRISCV64Unique", "PeerScoreX86_64StepsPart0",
     "PeerScoreX86_64StepsPart1", "PeerScoreX86_64StepsPart2", "PeerScoreX86_64StepsPart3",
     "PeerScoreX86_64StepsPart4", "PeerScoreX86_64StepsPart5",),
    ("PeerScoreARM64SegmentsPart0", "PeerScoreARM64SegmentsPart1", "PeerScoreARM64SegmentsPart2",
     "PeerScoreARM64SegmentsPart3", "PeerScoreRISCV64Boundary", "PeerScoreX86_64Steps",),
    ("PeerScoreARM64Segments", "PeerScoreRISCV64Memory", "PeerScoreX86_64Segments",),
    ("PeerScoreARM64View", "PeerScoreRISCV64Ops", "PeerScoreX86_64View",),
    ("PeerScoreARM64Facts", "PeerScoreARM64Held", "PeerScoreRISCV64Branch", "PeerScoreRISCV64Control",
     "PeerScoreX86_64Held",),
    ("PeerScoreARM64Compare", "PeerScoreARM64Headers", "PeerScoreARM64Saving",
     "PeerScoreRISCV64Writeback", "PeerScoreX86_64Flags", "PeerScoreX86_64Headers",),
    ("PeerScoreARM64ActiveBranch", "PeerScoreARM64Advance", "PeerScoreARM64ApplyCap",
     "PeerScoreARM64CapBranch", "PeerScoreARM64DeficitBranch", "PeerScoreARM64DoQuantum",
     "PeerScoreARM64EnabledBranch", "PeerScoreARM64ExcessBranch", "PeerScoreARM64Initialize",
     "PeerScoreARM64IpCountBoundary", "PeerScoreARM64JoinedBranch", "PeerScoreARM64JumpIndex",
     "PeerScoreARM64JumpIp", "PeerScoreARM64JumpPair", "PeerScoreARM64JumpParam",
     "PeerScoreARM64LoopCheck", "PeerScoreARM64OpAppAdd", "PeerScoreARM64OpAppMul",
     "PeerScoreARM64OpDeficitAdd", "PeerScoreARM64OpDeficitMul", "PeerScoreARM64OpDeficitSquare",
     "PeerScoreARM64OpDeficitSub", "PeerScoreARM64OpExcessAdd", "PeerScoreARM64OpExcessConvert",
     "PeerScoreARM64OpExcessMul", "PeerScoreARM64OpExcessSquare", "PeerScoreARM64OpFailureAdd",
     "PeerScoreARM64OpFailureMul", "PeerScoreARM64OpFirstAdd", "PeerScoreARM64OpFirstMul",
     "PeerScoreARM64OpInvalidAdd", "PeerScoreARM64OpInvalidMul", "PeerScoreARM64OpInvalidSquare",
     "PeerScoreARM64OpPenaltyAdd", "PeerScoreARM64OpPenaltyMul", "PeerScoreARM64OpPenaltySquare",
     "PeerScoreARM64OpPenaltySub", "PeerScoreARM64OpSumAdd", "PeerScoreARM64OpSumMul",
     "PeerScoreARM64OpTimeAdd", "PeerScoreARM64OpTimeConvert", "PeerScoreARM64OpTimeMin",
     "PeerScoreARM64OpTimeMul", "PeerScoreARM64PairTemp", "PeerScoreARM64PairTopic",
     "PeerScoreARM64ParamCheck", "PeerScoreARM64ParamsBoundary", "PeerScoreARM64PeerIdxBoundary",
     "PeerScoreARM64PeerTopicAtBoundary", "PeerScoreARM64PenaltyBranch", "PeerScoreARM64PrepareIndex",
     "PeerScoreARM64PreparePair", "PeerScoreARM64PrepareParam", "PeerScoreARM64Preserved",
     "PeerScoreARM64Push0", "PeerScoreARM64Push2", "PeerScoreARM64Push3", "PeerScoreARM64Push4",
     "PeerScoreARM64Push5", "PeerScoreARM64Push6", "PeerScoreARM64ReadIndex",
     "PeerScoreARM64ReadPair", "PeerScoreARM64ReadParam", "PeerScoreARM64RestoreTotal",
     "PeerScoreARM64SaveTotal", "PeerScoreARM64TestMesh", "PeerScoreRISCV64FloatingMemory",
     "PeerScoreRISCV64Minimum", "PeerScoreX86_64Activation", "PeerScoreX86_64Advance",
     "PeerScoreX86_64CompareCount", "PeerScoreX86_64Deficit", "PeerScoreX86_64Difference",
     "PeerScoreX86_64Disabled", "PeerScoreX86_64Divide", "PeerScoreX86_64Enabled",
     "PeerScoreX86_64Fallback", "PeerScoreX86_64Finish", "PeerScoreX86_64Half",
     "PeerScoreX86_64InitTotal", "PeerScoreX86_64IpCountBoundary", "PeerScoreX86_64Joined",
     "PeerScoreX86_64LoadCells", "PeerScoreX86_64LoopCheck", "PeerScoreX86_64OpAppAdd",
     "PeerScoreX86_64OpAppMul", "PeerScoreX86_64OpCapEq", "PeerScoreX86_64OpCapGt",
     "PeerScoreX86_64OpCapLt", "PeerScoreX86_64OpCapRead", "PeerScoreX86_64OpCapUnord",
     "PeerScoreX86_64OpCountFloat", "PeerScoreX86_64OpDeficitAdd", "PeerScoreX86_64OpDeficitMul",
     "PeerScoreX86_64OpDeficitSquare", "PeerScoreX86_64OpDeficitSub", "PeerScoreX86_64OpDouble",
     "PeerScoreX86_64OpExcessAdd", "PeerScoreX86_64OpExcessMul", "PeerScoreX86_64OpExcessSquare",
     "PeerScoreX86_64OpFailureAdd", "PeerScoreX86_64OpFailureMul", "PeerScoreX86_64OpFirstAdd",
     "PeerScoreX86_64OpFirstMul", "PeerScoreX86_64OpHalfFloat", "PeerScoreX86_64OpInvalidAdd",
     "PeerScoreX86_64OpInvalidMul", "PeerScoreX86_64OpInvalidSquare", "PeerScoreX86_64OpLowFloat",
     "PeerScoreX86_64OpPenaltyAdd", "PeerScoreX86_64OpPenaltyMul", "PeerScoreX86_64OpPenaltySquare",
     "PeerScoreX86_64OpPenaltySub", "PeerScoreX86_64OpSumAdd", "PeerScoreX86_64OpSumMul",
     "PeerScoreX86_64OpTimeAdd", "PeerScoreX86_64OpTimeEq", "PeerScoreX86_64OpTimeGt",
     "PeerScoreX86_64OpTimeLt", "PeerScoreX86_64OpTimeMul", "PeerScoreX86_64OpTimeRead",
     "PeerScoreX86_64OpTimeUnord", "PeerScoreX86_64PairTemp", "PeerScoreX86_64PairTopic",
     "PeerScoreX86_64ParamTemp", "PeerScoreX86_64ParamTemp2", "PeerScoreX86_64ParamsBoundary",
     "PeerScoreX86_64PeerIdxBoundary", "PeerScoreX86_64PeerTopicAtBoundary",
     "PeerScoreX86_64PrepareIndex", "PeerScoreX86_64PreparePair", "PeerScoreX86_64PrepareParam",
     "PeerScoreX86_64Preserved", "PeerScoreX86_64ReadIndex", "PeerScoreX86_64ReadPair",
     "PeerScoreX86_64ReadParam", "PeerScoreX86_64SaveNow", "PeerScoreX86_64SaveParam",
     "PeerScoreX86_64SaveTotal", "PeerScoreX86_64Scale", "PeerScoreX86_64Slots",
     "PeerScoreX86_64StoreTotal", "PeerScoreX86_64TestCap", "PeerScoreX86_64TestPenalty",
     "PeerScoreX86_64TestSign", "PeerScoreX86_64Unique",),
    ("PeerScoreARM64DoApp", "PeerScoreARM64DoDeficit", "PeerScoreARM64DoExcess",
     "PeerScoreARM64DoFailure", "PeerScoreARM64DoFirst", "PeerScoreARM64DoInvalid",
     "PeerScoreARM64DoPenalty", "PeerScoreARM64DoSum", "PeerScoreARM64DoTime", "PeerScoreARM64Enter",
     "PeerScoreARM64IpCountCall", "PeerScoreARM64ParamsCall", "PeerScoreARM64PeerIdxCall",
     "PeerScoreARM64PeerTopicAtCall", "PeerScoreRISCV64Progress", "PeerScoreX86_64DoApp",
     "PeerScoreX86_64DoDeficit", "PeerScoreX86_64DoExcess", "PeerScoreX86_64DoFailure",
     "PeerScoreX86_64DoFirst", "PeerScoreX86_64DoInvalid", "PeerScoreX86_64DoPenalty",
     "PeerScoreX86_64DoSum", "PeerScoreX86_64IpCountCall", "PeerScoreX86_64JumpIndex",
     "PeerScoreX86_64JumpIp", "PeerScoreX86_64JumpPair", "PeerScoreX86_64JumpParam",
     "PeerScoreX86_64MinCap", "PeerScoreX86_64MinTime", "PeerScoreX86_64ParamsCall",
     "PeerScoreX86_64PeerIdxCall", "PeerScoreX86_64PeerTopicAtCall", "PeerScoreX86_64Pushed",
     "PeerScoreX86_64Quantum", "PeerScoreX86_64Unsigned",),
    ("PeerScoreARM64Active", "PeerScoreARM64Colocation", "PeerScoreARM64GetCell",
     "PeerScoreARM64Global", "PeerScoreARM64Lookup", "PeerScoreARM64Start", "PeerScoreRISCV64Flow",
     "PeerScoreRISCV64Operands", "PeerScoreX86_64Adjust", "PeerScoreX86_64DoTime",
     "PeerScoreX86_64Global", "PeerScoreX86_64Push0", "PeerScoreX86_64Push1", "PeerScoreX86_64Push2",
     "PeerScoreX86_64Push3", "PeerScoreX86_64Push4", "PeerScoreX86_64Push5", "PeerScoreX86_64Start",),
    ("PeerScoreARM64Topics", "PeerScoreRISCV64AppOps", "PeerScoreRISCV64CapLoads",
     "PeerScoreRISCV64ColocationOps", "PeerScoreRISCV64Compare", "PeerScoreRISCV64FailureOps",
     "PeerScoreRISCV64Fields", "PeerScoreRISCV64FirstOps", "PeerScoreRISCV64InvalidOps",
     "PeerScoreRISCV64MeshOps", "PeerScoreRISCV64PenaltyOps", "PeerScoreRISCV64TestMeshOps",
     "PeerScoreRISCV64TestPenaltyOps", "PeerScoreRISCV64TimeOps", "PeerScoreRISCV64TotalOps",
     "PeerScoreX86_64Colocation", "PeerScoreX86_64Enter", "PeerScoreX86_64GetCell",
     "PeerScoreX86_64Lookup", "PeerScoreX86_64MeshValue",),
    ("PeerScoreARM64Compute", "PeerScoreRISCV64Condition", "PeerScoreRISCV64Contribution",
     "PeerScoreRISCV64Placement", "PeerScoreX86_64ActiveValue",),
    ("PeerScoreARM64Publish", "PeerScoreRISCV64Deficit", "PeerScoreRISCV64ExtraOps",
     "PeerScoreRISCV64Headers", "PeerScoreRISCV64Penalty", "PeerScoreX86_64Topics",),
    ("PeerScoreARM64Restore", "PeerScoreRISCV64IpCountCall", "PeerScoreRISCV64ParamsBoundary",
     "PeerScoreRISCV64PeerIdxBoundary", "PeerScoreRISCV64PeerTopicAtBoundary",
     "PeerScoreRISCV64Scratch", "PeerScoreX86_64Compute",),
    ("PeerScoreARM64Bounds", "PeerScoreARM64ScanSafe", "PeerScoreRISCV64CapNan",
     "PeerScoreRISCV64Division", "PeerScoreRISCV64ParamsCall", "PeerScoreRISCV64PeerIdxCall",
     "PeerScoreRISCV64PeerTopicAtCall", "PeerScoreRISCV64Rounded", "PeerScoreRISCV64ScanSafe",
     "PeerScoreRISCV64TimeNan", "PeerScoreX86_64Publish",),
    ("PeerScoreARM64Safe", "PeerScoreRISCV64CapMin", "PeerScoreRISCV64Integer",
     "PeerScoreRISCV64TimeMin", "PeerScoreX86_64Restore",),
    ("PeerScoreARM64Equal", "PeerScoreRISCV64Caps", "PeerScoreRISCV64Slots", "PeerScoreX86_64Bounds",
     "PeerScoreX86_64ScanSafe",),
    ("PeerScoreRISCV64Colocation", "PeerScoreRISCV64Enter", "PeerScoreRISCV64Local",
     "PeerScoreRISCV64Quanta", "PeerScoreX86_64LeafSafe",),
    ("PeerScoreRISCV64Active", "PeerScoreRISCV64Context", "PeerScoreRISCV64Restore",
     "PeerScoreX86_64Safe",),
    ("PeerScoreRISCV64Cursor", "PeerScoreRISCV64IndexArgs", "PeerScoreRISCV64IndexRead",
     "PeerScoreRISCV64IpArgs", "PeerScoreRISCV64PairArgs", "PeerScoreRISCV64PairRead",
     "PeerScoreRISCV64ParamArgs", "PeerScoreX86_64Equal",),
    ("PeerScoreRISCV64Begin", "PeerScoreRISCV64CallIpCount", "PeerScoreRISCV64CallParams",
     "PeerScoreRISCV64CallPeerIdx", "PeerScoreRISCV64CallPeerTopicAt",),
    ("PeerScoreRISCV64Body",),
    ("PeerScoreRISCV64Topics",),
    ("PeerScoreRISCV64Compute",),
    ("PeerScoreRISCV64Complete",),
    ("PeerScoreRISCV64Bounds",),
    ("PeerScoreRISCV64Safe",),
    ("PeerScoreRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.PeerScore" then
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
    if len(prior) != 13002:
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
        filename = f"PeerScore{isa}Equal"
        prefix = f"Libp2p.PeerScore.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="score-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
