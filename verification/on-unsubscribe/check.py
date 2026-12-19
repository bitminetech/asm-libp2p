#!/usr/bin/env python3
"""Check the local topic unsubscription Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/on-unsubscribe")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "929e77a0c61ed9892da785ee1ce0661e787a752a"
PRIOR_CANDIDATE = "944338c30c5c0a2adb72c2493790f50b6b142ddc"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BackoffSecs", "BackoffSecsRISCV64Decode", "BackoffSecsRISCV64Interleavings",
     "BehaviourPenaltyRISCV64Control", "BehaviourPenaltyRISCV64Decode", "BehaviourPenaltyRounding",
     "BehaviourPenaltyX86_64Steps", "DecayRISCV64Control", "DecayRISCV64Decode",
     "DecayRISCV64Expansion", "DecayRISCV64Numerics", "DecayRISCV64Shift", "DecayRounding",
     "GSAllocARM64Steps", "GSAllocRISCV64Decode", "GSAllocReference", "GSAnnounceARM64Steps",
     "GSAnnounceRISCV64Decode", "GSAnnounceRISCV64Probe", "GSPushARM64Steps", "GSPushFields",
     "GSPushRISCV64Decode", "GSRpcARM64Steps", "GSRpcRISCV64Decode", "GSSendGraftARM64Steps",
     "GSSendPruneARM64Steps", "GSSendPruneRISCV64Decode", "GSSendSubARM64Steps",
     "GSSendSubRISCV64Decode", "HeapFreeARM64Steps", "HeapFreeMetadata", "HeapFreeRISCV64Decode",
     "HeapFreeRISCV64Unique", "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps",
     "IdxAddReduction", "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings",
     "IdxFindReference", "IdxFindX86_64Steps", "KeepOutboundPlan", "KeepOutboundRISCV64Decode",
     "KeepOutboundReference", "ListOutboundRISCV64Decode", "ListOutboundRISCV64Interleavings",
     "MeshRemoveARM64Steps", "MeshRemoveRISCV64Steps", "MplexEmitBounds", "MplexEmitMemory",
     "MsPutRISCV64Decode", "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps",
     "MuxRstRISCV64Decode", "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings",
     "OnStreamCloseReference", "OnStreamCloseX86_64Steps", "PbNextReference",
     "PeerConnsRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerOtherX86_64Steps", "PeerReleaseReference", "PruneToARM64Steps", "PruneToRISCV64Decode",
     "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QFinRISCV64Decode",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags", "RandomBelowNumber",
     "RandomBlockReference", "ScoreDeliveryARM64Steps", "ScoreDeliveryReference",
     "ScoreInvalidRISCV64Decode", "ScoreInvalidReference", "ScoreMeshLeaveARM64Steps",
     "ScoreMeshLeaveRISCV64Decode0", "ScoreMeshLeaveRISCV64Decode1", "ScoreMeshLeaveRISCV64Decode2",
     "ScoreMeshLeaveRISCV64Decode3", "ScoreMeshLeaveRISCV64Decode4", "ScoreMeshLeaveRISCV64Decode5",
     "ScoreMeshLeaveRISCV64Decode6", "ScoreMeshLeaveRISCV64Decode7", "ScoreMeshLeaveRISCV64Decode8",
     "ScoreMeshLeaveRISCV64Decode9", "ShellClockX86_64LinuxEffect", "ShellLayoutReference",
     "ShuffleOrder",),
    ("BackoffSecsARM64", "BackoffSecsRISCV64Fetch", "BackoffSecsRISCV64Scalar",
     "BackoffSecsX86_64Steps", "BehaviourPenaltyRISCV64Fetch", "BehaviourPenaltyRISCV64Jam",
     "BehaviourPenaltyRISCV64Normalize", "BehaviourPenaltyRISCV64PublicTrace",
     "BehaviourPenaltyRISCV64SumNormalize", "BehaviourPenaltyUnits", "ChunkTakeX86_64Effects",
     "CtlPruneX86_64Effects", "DecayARM64Rounding", "DecayRISCV64Fetch", "DecayRISCV64Retire",
     "DecayRISCV64Tininess", "DecayX86_64Rounding", "FieldBytesReference", "GSAllocARM64Segments",
     "GSAllocRISCV64Fetch", "GSAllocRISCV64Unique", "GSAllocX86_64Effects", "GSAnnounceARM64Segments",
     "GSAnnounceRISCV64Fetch", "GSAnnounceX86_64Effects", "GSPushARM64Segments", "GSPushRISCV64Fetch",
     "GSPushRISCV64Unique", "GSPushX86_64Effects", "GSRpcARM64Segments", "GSRpcRISCV64Fetch",
     "GSRpcX86_64Effects", "GSSendGraftARM64Segments", "GSSendPruneARM64Segments",
     "GSSendPruneRISCV64Fetch", "GSSendPruneX86_64Effects", "GSSendSubARM64Segments",
     "GSSendSubRISCV64Fetch", "GSSendSubX86_64Effects", "HeapFreeARM64Segments", "HeapFreeFields",
     "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxDelReference",
     "IdxDelX86_64Effects", "IdxFindBounds", "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps",
     "IdxFindX86_64Locality", "IdxFindX86_64Segments", "KeepOutboundCursor",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "McSentX86_64Steps",
     "MeshRemoveARM64Segments", "MeshRemoveRISCV64Fetch", "MeshRemoveX86_64Effects",
     "MplexEmitSchedule", "MplexEmitX86_64Agree", "MplexEmitX86_64Effects", "MsPutRISCV64Fetch",
     "MsPutRISCV64Steps", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch",
     "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments", "PbNextX86_64Steps",
     "PeerConnsRISCV64Steps", "PeerEvictARM64Segments", "PeerEvictX86_64Segments",
     "PruneToARM64Segments", "PruneToRISCV64Fetch", "PruneToX86_64Effects", "QEventRISCV64Fetch",
     "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch", "RandomBlockPack", "ScoreDeliveryX86_64Steps",
     "ScoreInvalidRISCV64Fetch", "ScoreInvalidRISCV64Unique", "ScoreMeshLeaveRISCV64Decode",
     "ScoreMeshLeaveX86_64Steps", "SeenFindReference", "ShellLayoutARM64Steps",
     "StreamQueueX86_64Effects",),
    ("BackoffSecsARM64Concurrency", "BackoffSecsRISCV64Boundary", "BackoffSecsX86_64",
     "BehaviourPenaltyARM64Dyadic", "BehaviourPenaltyRISCV64AlignmentMath",
     "BehaviourPenaltyRISCV64CountRound", "BehaviourPenaltyRISCV64Finish",
     "BehaviourPenaltyRISCV64Retire", "ChunkTakeX86_64Steps", "CtlPruneReference",
     "CtlPruneX86_64Steps", "DecayRISCV64Boundary", "DecayRISCV64Scalar", "DecayX86_64Encoding",
     "GSAllocX86_64Part0", "GSAllocX86_64Part1", "GSAllocX86_64Part2", "GSAnnounceX86_64Count",
     "GSAnnounceX86_64Exit", "GSAnnounceX86_64Inner", "GSAnnounceX86_64Outer", "GSPushX86_64Steps",
     "GSRpcX86_64Count", "GSRpcX86_64Inner", "GSRpcX86_64Outer", "GSSendPruneX86_64Count",
     "GSSendPruneX86_64Inner", "GSSendPruneX86_64Outer", "GSSendSubX86_64Count",
     "GSSendSubX86_64Inner", "GSSendSubX86_64Outer", "HeapFreeWords", "HeapFreeX86_64Effect",
     "IdLessRISCV64Boundary", "IdxDelBounds", "IdxDelX86_64Part0", "IdxDelX86_64Part1",
     "IdxDelX86_64Part2", "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop",
     "IdxFindX86_64Schedule", "KeepOutboundWalk", "ListOutboundRISCV64Boundary",
     "ListOutboundRISCV64Steps", "MeshRemoveX86_64Steps", "MplexEmitCompose", "MplexEmitReceipts",
     "MplexEmitX86_64Reserve", "MplexEmitX86_64Step0", "MplexEmitX86_64Step112",
     "MplexEmitX86_64Step128", "MplexEmitX86_64Step144", "MplexEmitX86_64Step16",
     "MplexEmitX86_64Step160", "MplexEmitX86_64Step32", "MplexEmitX86_64Step48",
     "MplexEmitX86_64Step64", "MplexEmitX86_64Step80", "MplexEmitX86_64Step96", "MsPutRISCV64RAM",
     "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps",
     "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready", "PbNextX86_64Segments",
     "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps", "PruneToX86_64Count", "PruneToX86_64Exit",
     "PruneToX86_64Inner", "PruneToX86_64Outer", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "RandomBlockARM64Call",
     "RandomBlockMaterial", "ScoreDeliveryX86_64Segments", "ScoreInvalidRISCV64Deterministic",
     "ScoreMeshLeaveRISCV64Fetch", "ScoreMeshLeaveX86_64Segments", "StreamQueueX86_64Steps",),
    ("BackoffSecsARM64Equal", "BackoffSecsRISCV64Locality", "BackoffSecsX86_64Concurrency",
     "BehaviourPenaltyARM64AddAlignment", "BehaviourPenaltyARM64Sticky",
     "BehaviourPenaltyRISCV64CountPath", "BehaviourPenaltyRISCV64RoundLeaf",
     "BehaviourPenaltyRISCV64Scalar", "BehaviourPenaltyX86_64Conversion", "ChunkTakeX86_64Segments",
     "CtlPruneGeometry", "CtlPruneX86_64Segments", "DecayRISCV64Fields", "DecayRISCV64Public",
     "DecayRISCV64Registers", "DecayRISCV64Segments", "DecayRISCV64Threshold",
     "GSAllocRISCV64Boundary", "GSAllocWords", "GSAllocX86_64Steps", "GSAnnounceRISCV64Boundary",
     "GSAnnounceX86_64Steps", "GSPushRISCV64Boundary", "GSPushX86_64Segments", "GSRpcRISCV64Boundary",
     "GSRpcX86_64Steps", "GSSendPruneRISCV64Boundary", "GSSendPruneX86_64Steps",
     "GSSendSubRISCV64Boundary", "GSSendSubX86_64Steps", "HeapFreeRISCV64Boundary",
     "HeapFreeX86_64Steps0", "HeapFreeX86_64Steps1", "HeapFreeX86_64Steps2", "IdLessRISCV64Support",
     "IdxDelX86_64Length", "IdxDelX86_64Steps", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes",
     "KeepOutboundSearch", "ListOutboundRISCV64", "MeshRemoveX86_64Segments", "MplexEmitMove",
     "MplexEmitX86_64Group0", "MplexEmitX86_64Group112", "MplexEmitX86_64Group128",
     "MplexEmitX86_64Group144", "MplexEmitX86_64Group16", "MplexEmitX86_64Group160",
     "MplexEmitX86_64Group32", "MplexEmitX86_64Group48", "MplexEmitX86_64Group64",
     "MplexEmitX86_64Group80", "MplexEmitX86_64Group96", "MplexEmitX86_64Transfer",
     "MsPutRISCV64Boundary", "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary",
     "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule", "PruneToRISCV64Boundary",
     "PruneToX86_64Steps", "QEventRISCV64Support", "QFinRISCV64Boundary", "QStreamOfRISCV64Support",
     "RandomBlockGeometry", "ScoreInvalidRISCV64Boundary", "ScoreMeshLeaveRISCV64Round",
     "SeenFindTransport", "StreamQueueX86_64Segments",),
    ("BackoffSecsRISCV64Path", "BackoffSecsX86_64Equal", "BehaviourPenaltyARM64Far",
     "BehaviourPenaltyRISCV64AlignWord", "BehaviourPenaltyRISCV64Arithmetic",
     "BehaviourPenaltyRISCV64Boundary", "BehaviourPenaltyRISCV64Registers",
     "BehaviourPenaltyX86_64AddRound", "ChunkTakeFields", "CtlPruneBuffers", "DecayRISCV64Normalize",
     "DecayRISCV64Refine", "DecayRISCV64RoundBits", "DecayRISCV64Scan", "DecayRISCV64Special",
     "GSAllocRISCV64Safe", "GSAllocX86_64Segments", "GSAnnounceX86_64Segments", "GSRpcWords",
     "GSRpcX86_64Segments", "GSSendPruneX86_64Segments", "GSSendSubX86_64Segments",
     "HeapFreeX86_64Steps", "IdxDelX86_64Segments", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse",
     "KeepOutboundLoops", "KeepOutboundRISCV64Boundary", "MplexEmitX86_64Steps",
     "MsPutRISCV64Locality", "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality",
     "PeerReleaseARM64Loop", "PruneToX86_64Segments", "RandomBlockARM64Grants", "RandomBlockBounds",
     "StreamQueueReference",),
    ("BackoffSecsRISCV64Equal", "BehaviourPenaltyARM64Add", "BehaviourPenaltyRISCV64AlignPath",
     "BehaviourPenaltyRISCV64Refine", "BehaviourPenaltyRISCV64RoundedPath",
     "BehaviourPenaltyX86_64AddAlign", "CtlPruneAddress", "DecayRISCV64Finite", "DecayRISCV64Quantum",
     "DecayRISCV64Schedule", "GSRpcEdits", "GSRpcLimits", "HeapFreeX86_64Segments",
     "IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "KeepOutboundSimulation",
     "MplexEmitFits", "MplexEmitX86_64Segments", "MsPutRISCV64Path", "OnStreamCloseRISCV64Path",
     "PeerReleaseARM64Call", "RandomBelowARM64Fetch", "RandomBlockARM64Fetch",
     "RandomBlockARM64Strict", "RandomBlockLocals", "ScoreDeliveryARM64Segments",
     "ScoreMeshLeaveARM64Segments", "ShuffleARM64Fetch",),
    ("BehaviourPenaltyRISCV64Fields", "BehaviourPenaltyRISCV64FinitePath",
     "BehaviourPenaltyRISCV64Schedule", "BehaviourPenaltyRISCV64Sort", "BehaviourPenaltyX86_64Add",
     "CtlPruneInput", "DecayRISCV64Discard", "DecayRISCV64Invariants", "GSSendGraftWords",
     "GSSendPruneWords", "GSSendSubWords", "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar",
     "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsPutRISCV64Observations",
     "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar",
     "PeerReleaseARM64Equal", "RandomBelowARM64Steps", "RandomBelowGeometry", "RandomBlockARM64Steps",
     "ScoreDeliveryARM64Number",),
    ("BehaviourPenaltyRISCV64Entry", "BehaviourPenaltyRISCV64FiniteReference",
     "BehaviourPenaltyRISCV64Invariants", "CtlPruneBytes", "CtlPruneResult", "DecayRISCV64Loads",
     "DecayRISCV64Pack", "DecayRISCV64Tail", "GSAnnounceReference", "GSSendGraftSpan",
     "GSSendPruneSpan", "GSSendSubSpan", "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access",
     "MsPutRISCV64Branches", "MsPutRISCV64Ops", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory",
     "PeerEvictX86_64Memory", "PruneToReference", "RandomBelowARM64Round", "RandomBelowFrame",
     "RandomBlockARM64Save", "ScoreDeliveryARM64Min", "ScoreDeliveryX86_64Number",
     "ScoreMeshLeaveRISCV64Align",),
    ("BehaviourPenaltyRISCV64Loads", "BehaviourPenaltyRISCV64Numeric", "BehaviourPenaltyRISCV64Tail",
     "CtlPruneRemoval", "CtlPruneX86_64View", "DecayRISCV64Middle", "DecayRISCV64RoundMath",
     "GSAllocARM64Memory", "GSAllocRISCV64Memory", "GSAnnounceRISCV64Memory", "GSPushRISCV64Memory",
     "GSRpcRISCV64Memory", "GSSendPruneRISCV64Memory", "GSSendSubRISCV64Memory",
     "HeapFreeARM64Memory", "HeapFreeRISCV64Memory", "IdxDelX86_64Memory",
     "KeepOutboundRISCV64Memory", "MsPutRISCV64Store", "OnStreamCloseRISCV64Return",
     "PbNextX86_64Memory", "PeerEvictX86_64Setup", "PruneToRISCV64Memory", "QFinRISCV64Ops",
     "RandomBelowARM64Loop", "RandomBelowStore", "RandomBlockARM64Prefix", "ScoreDeliveryARM64Found",
     "ScoreDeliveryX86_64Found", "ScoreDeliveryX86_64Min", "ScoreInvalidRISCV64Ops",
     "ScoreMeshLeaveRISCV64Finite", "ScoreRejectedRISCV64CounterTail", "ShuffleGeometry",),
    ("BehaviourPenaltyRISCV64Middle", "CtlPruneX86_64Slots", "DecayRISCV64Nonzero",
     "GSAllocARM64Back", "GSAllocARM64Safe", "GSAllocRISCV64Ops", "GSAllocX86_64Memory",
     "GSAnnounceRISCV64Ops", "GSPushRISCV64Ops", "GSRpcRISCV64Ops", "GSSendPruneRISCV64Ops",
     "GSSendSubRISCV64Ops", "HeapFreeARM64ABI", "HeapFreeARM64Entry", "HeapFreeARM64Flags",
     "HeapFreeARM64Probe", "HeapFreeARM64Top", "HeapFreeRISCV64Ops", "HeapFreeX86_64Memory",
     "IdxDelX86_64Frame", "KeepOutboundRISCV64BranchOps", "KeepOutboundRISCV64Move",
     "KeepOutboundRISCV64Spill", "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops",
     "PbNextX86_64Invariant", "PruneToRISCV64Ops", "RandomBlockARM64Jump", "ScoreDeliveryARM64Memory",
     "ScoreDeliveryX86_64Memory", "ScoreInvalidRISCV64Recorded", "ScoreMeshLeaveRISCV64Flow",
     "ShuffleSwap",),
    ("BehaviourPenaltyRISCV64Call", "CtlPruneX86_64Begin", "DecayRISCV64Call", "GSAllocARM64Advance",
     "GSAllocARM64Exhausted", "GSAllocARM64Finish", "GSAllocARM64Grow", "GSAllocARM64Init",
     "GSAllocARM64Ready", "GSAllocARM64Split", "GSAllocARM64Start", "GSAllocARM64Take",
     "GSAllocARM64TakeNext", "GSAllocARM64Toolarge", "GSAllocRISCV64Recorded", "GSAllocX86_64Back",
     "GSAllocX86_64Safe", "GSAnnounceRISCV64Recorded", "GSPushRISCV64Recorded",
     "GSRpcRISCV64Recorded", "GSSendPruneRISCV64Recorded", "GSSendSubRISCV64Recorded",
     "HeapFreeARM64Detach00", "HeapFreeARM64Detach01", "HeapFreeARM64Detach10",
     "HeapFreeARM64Detach11", "HeapFreeARM64Insert0", "HeapFreeARM64Insert1", "HeapFreeARM64Setup",
     "HeapFreeRISCV64Recorded", "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1",
     "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1", "HeapFreeX86_64Leave", "HeapFreeX86_64Parts",
     "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1", "HeapFreeX86_64Setup", "HeapFreeX86_64Top0",
     "HeapFreeX86_64Top1", "IdxDelX86_64Init", "IdxDelX86_64Rounds", "KeepOutboundRISCV64Saved",
     "MsPutRISCV64Loop", "PbNextX86_64Advance", "PbNextX86_64Enter", "PbNextX86_64Exit",
     "PbNextX86_64FixedLast", "PbNextX86_64FixedMore", "PbNextX86_64Integer", "PbNextX86_64Narrow",
     "PbNextX86_64NarrowShort", "PbNextX86_64NoInput", "PbNextX86_64Overflow", "PbNextX86_64Oversize",
     "PbNextX86_64Short", "PbNextX86_64Slice", "PbNextX86_64Start", "PbNextX86_64Tenth",
     "PbNextX86_64Terminal", "PbNextX86_64Unknown", "PbNextX86_64Wide", "PbNextX86_64WideShort",
     "PbNextX86_64WireBytes", "PbNextX86_64WireZero", "PbNextX86_64Zero", "PruneToRISCV64Recorded",
     "RandomBlockARM64Tail", "ScoreInvalidRISCV64Branch", "ScoreMeshLeaveRISCV64HiddenSteps",
     "ScoreMeshLeaveRISCV64NanSteps", "ScoreMeshLeaveRISCV64PackSteps",
     "ScoreMeshLeaveRISCV64ShiftSteps", "ScoreMeshLeaveRISCV64SplitSteps",
     "ScoreMeshLeaveRISCV64SumSteps", "ScoreRejectedRISCV64CounterCall", "ShuffleRound",),
    ("BehaviourPenaltyRISCV64Equal", "CtlPruneX86_64Enter", "DecayRISCV64Equal", "GSAllocARM64Equal",
     "GSAllocRISCV64Branch", "GSAllocX86_64Advance", "GSAllocX86_64Exhausted", "GSAllocX86_64Finish",
     "GSAllocX86_64Grow", "GSAllocX86_64Init", "GSAllocX86_64Ready", "GSAllocX86_64Split",
     "GSAllocX86_64Start", "GSAllocX86_64Take", "GSAllocX86_64TakeNext", "GSAllocX86_64Toolarge",
     "HeapFreeARM64Walk", "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar", "HeapFreeX86_64Detach00",
     "HeapFreeX86_64Detach01", "HeapFreeX86_64Detach10", "HeapFreeX86_64Detach11",
     "HeapFreeX86_64Promote", "IdxDelX86_64Bytes", "KeepOutboundRISCV64Data", "MsPutRISCV64Setup",
     "PbNextX86_64Execution", "RandomBlockARM64Verified", "ScoreMeshLeaveRISCV64Pack",
     "ScoreMeshLeaveRISCV64Shift", "ShufflePass",),
    ("CtlPruneX86_64Prepare", "GSAllocX86_64Equal", "GSRpcARM64Memory", "HeapFreeARM64Equal",
     "HeapFreeRISCV64Loop", "HeapFreeX86_64Walk", "IdxDelX86_64Hash", "KeepOutboundRISCV64Restore",
     "MsPutRISCV64Call", "PbNextX86_64Equal", "RandomBlockARM64Equal",
     "ScoreDecayRISCV64RegisterFile", "ScoreMeshLeaveRISCV64Normalize", "ShuffleAccess",),
    ("CtlPruneX86_64Decoder", "GSPushARM64Memory", "GSRpcARM64Read", "GSRpcX86_64Memory",
     "HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0",
     "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01",
     "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0",
     "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1",
     "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1",
     "HeapFreeX86_64Equal", "IdxDelX86_64Start", "KeepOutboundRISCV64Return", "MsPutRISCV64Equal",
     "RandomBelowARM64Reads", "ScoreMeshLeaveRISCV64Arithmetic", "ShuffleARM64Writes",),
    ("ChunkTakeX86_64Memory", "CtlPruneX86_64Scan", "GSAllocRISCV64Ready", "GSPushARM64Setup",
     "GSPushX86_64Memory", "GSRpcARM64Init", "GSRpcX86_64Read", "HeapFreeRISCV64Walk",
     "IdxDelX86_64Probe", "KeepOutboundRISCV64Control", "RandomBelowARM64Child",
     "ScoreMeshLeaveRISCV64Unpack",),
    ("ChunkTakeX86_64Setup", "CtlPruneX86_64Test", "GSAllocRISCV64Control", "GSPushARM64Call",
     "GSPushX86_64Setup", "GSRpcARM64Lengths", "GSRpcX86_64Init", "HeapFreeRISCV64Finish",
     "IdxDelX86_64Occupied", "KeepOutboundRISCV64Branch", "RandomBelowARM64Grants",
     "ScoreMeshLeaveRISCV64Nan",),
    ("ChunkTakeX86_64Call", "CtlPruneX86_64Update", "GSAllocRISCV64Frame", "GSPushARM64Restore",
     "GSPushX86_64Call", "GSRpcARM64Before", "GSRpcX86_64Lengths", "HeapFreeRISCV64Safety",
     "IdxDelX86_64Finish", "IdxDelX86_64Jumps", "KeepOutboundRISCV64LoopState",
     "RandomBelowARM64Start", "ScoreMeshLeaveRISCV64Add",),
    ("ChunkTakeX86_64Restore", "CtlPruneX86_64Advance", "GSAllocRISCV64Advance",
     "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow", "GSAllocRISCV64Init",
     "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split", "GSAllocRISCV64Start",
     "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "GSPushARM64Probe", "GSPushX86_64Restore",
     "GSRpcARM64Call", "GSRpcX86_64Before", "HeapFreeRISCV64Equal", "IdxDelX86_64Advance",
     "KeepOutboundRISCV64CellOps", "RandomBelowARM64Setup",),
    ("ChunkTakeX86_64Held", "CtlPruneX86_64BadDelay", "CtlPruneX86_64BadName",
     "CtlPruneX86_64Extension", "CtlPruneX86_64LongDelay", "CtlPruneX86_64Name",
     "CtlPruneX86_64ShortDelay", "GSAllocRISCV64Equal", "GSPushARM64Tag", "GSPushRISCV64Frame",
     "GSPushX86_64Probe", "GSRpcARM64Resume", "GSRpcX86_64Call", "IdxDelX86_64Move",
     "RandomBelowARM64Tail", "ScoreInvalidRISCV64Finish",),
    ("ChunkTakeX86_64Start", "CtlPruneX86_64Merge", "GSPushARM64Peer", "GSPushRISCV64Finish",
     "GSPushRISCV64Transfer", "GSPushX86_64Tag", "GSRpcARM64Check", "GSRpcRISCV64Frame",
     "GSRpcRISCV64Unique", "GSRpcX86_64Resume", "IdxDelX86_64Sides", "RandomBelowARM64Covered",
     "ScoreInvalidRISCV64Absent", "ScoreInvalidRISCV64Disabled", "ScoreInvalidRISCV64Empty",
     "ScoreInvalidRISCV64Found",),
    ("ChunkTakeX86_64Copy", "CtlPruneX86_64Decode", "GSPushARM64Size", "GSPushRISCV64Nested",
     "GSPushX86_64Peer", "GSRpcARM64Bytes", "GSRpcRISCV64Control", "GSRpcRISCV64Delta",
     "GSRpcRISCV64Transfer", "GSRpcX86_64Check", "IdxDelX86_64Choose", "RandomBelowARM64Verified",
     "ScoreInvalidRISCV64Safe", "ScoreRejectedRISCV64CounterAbsent",
     "ScoreRejectedRISCV64CounterDisabled", "ScoreRejectedRISCV64CounterEmpty",),
    ("ChunkTakeX86_64Loop", "CtlPruneX86_64Tracking", "GSPushARM64Gates", "GSPushRISCV64Control",
     "GSPushX86_64Size", "GSRpcARM64Emit", "GSRpcRISCV64Byte", "GSRpcRISCV64Spills",
     "GSRpcX86_64Bytes", "IdxDelX86_64Traverse", "RandomBelowARM64Equal", "ScoreInvalidRISCV64Equal",),
    ("ChunkTakeX86_64Book", "CtlPruneX86_64WalkDifferent", "CtlPruneX86_64WalkEndName",
     "CtlPruneX86_64WalkExhaust", "CtlPruneX86_64WalkInspect", "CtlPruneX86_64WalkLaunch",
     "CtlPruneX86_64WalkMatch", "CtlPruneX86_64WalkMismatch", "CtlPruneX86_64WalkReject",
     "CtlPruneX86_64WalkSkip", "CtlPruneX86_64WalkUnused", "GSPushARM64Release", "GSPushRISCV64Read",
     "GSPushX86_64Gates", "GSRpcARM64Key", "GSRpcRISCV64Nested", "GSRpcRISCV64Read",
     "GSRpcRISCV64Shifts", "GSRpcX86_64Emit", "IdxDelX86_64Verify", "ScoreRejectedRISCV64CounterSkip",
     "ShuffleARM64Block",),
    ("ChunkTakeX86_64Partial", "ChunkTakeX86_64Release", "CtlPruneX86_64Search", "GSPushARM64Chunk",
     "GSPushRISCV64Tag", "GSPushX86_64Release", "GSRpcARM64Phase", "GSRpcRISCV64Held",
     "GSRpcX86_64Key", "IdxDelX86_64Equal", "ScoreRejectedRISCV64Counter", "ShuffleARM64Child",),
    ("ChunkTakeX86_64Equal", "GSPushARM64Attach", "GSPushRISCV64Peer", "GSPushX86_64Chunk",
     "GSRpcARM64Restore", "GSRpcRISCV64Check", "GSRpcRISCV64Finish", "GSRpcRISCV64Inner",
     "GSRpcRISCV64Key", "GSRpcRISCV64Lengths", "GSRpcRISCV64Outer", "GSRpcRISCV64Reserve",
     "GSRpcRISCV64Start", "GSRpcX86_64Phase", "MeshRemoveRISCV64Boundary",
     "ScoreMeshLeaveRISCV64Boundary", "ShuffleARM64Grants", "StreamQueueX86_64Memory",),
    ("GSPushARM64Equal", "GSPushRISCV64Size", "GSPushX86_64Attach", "GSRpcARM64Equal",
     "GSRpcRISCV64Before", "GSRpcRISCV64Emit", "GSRpcX86_64Restore", "MeshRemoveRISCV64Memory",
     "MplexEmitX86_64Deterministic", "ScoreMeshLeaveRISCV64Memory", "ShuffleARM64Invoke",),
    ("GSPushRISCV64Gates", "GSPushX86_64Equal", "GSRpcRISCV64Phase", "GSRpcX86_64Equal",
     "GSSendGraftARM64Memory", "GSSendPruneARM64Memory", "GSSendSubARM64Memory",
     "MeshRemoveRISCV64Ops", "MplexEmitX86_64Invoke", "ScoreMeshLeaveRISCV64Ops", "ShuffleARM64Steps",),
    ("GSPushRISCV64Chunk", "GSPushRISCV64Release", "GSRpcRISCV64Safety", "GSSendGraftARM64Init",
     "GSSendPruneARM64Init", "GSSendPruneX86_64Memory", "GSSendSubARM64Init", "GSSendSubX86_64Memory",
     "MeshRemoveRISCV64Recorded", "MplexEmitX86_64Space", "ScoreMeshLeaveRISCV64Recorded",
     "ShuffleARM64Test",),
    ("GSPushRISCV64Attach", "GSRpcRISCV64Equal", "GSSendGraftARM64Call", "GSSendGraftARM64Lengths",
     "GSSendPruneARM64Call", "GSSendPruneARM64Lengths", "GSSendPruneX86_64Init", "GSSendSubARM64Call",
     "GSSendSubARM64Lengths", "GSSendSubX86_64Init", "MeshRemoveRISCV64Frame",
     "MplexEmitX86_64Applied", "MplexEmitX86_64Receipt", "ScoreMeshLeaveARM64Memory",
     "ScoreMeshLeaveRISCV64Branch", "ScoreMeshLeaveRISCV64Frame",),
    ("GSPushRISCV64Call", "GSSendGraftARM64Before", "GSSendGraftARM64Reserve",
     "GSSendPruneARM64Before", "GSSendPruneARM64Reserve", "GSSendPruneX86_64Call",
     "GSSendPruneX86_64Lengths", "GSSendSubARM64Before", "GSSendSubARM64Reserve",
     "GSSendSubX86_64Call", "GSSendSubX86_64Lengths", "MeshRemoveRISCV64Delta",
     "MplexEmitX86_64Bridge", "ScoreMeshLeaveARM64Absent", "ScoreMeshLeaveARM64Disabled",
     "ScoreMeshLeaveARM64Empty", "ScoreMeshLeaveARM64Met", "ScoreMeshLeaveARM64Outside",
     "ScoreMeshLeaveARM64Penalty", "ScoreMeshLeaveARM64Young", "ScoreMeshLeaveRISCV64Delta",
     "ScoreMeshLeaveRISCV64Window",),
    ("GSPushRISCV64Safety", "GSSendGraftARM64Read", "GSSendPruneARM64Read", "GSSendPruneX86_64Before",
     "GSSendPruneX86_64Reserve", "GSSendSubARM64Read", "GSSendSubX86_64Before",
     "GSSendSubX86_64Reserve", "MeshRemoveRISCV64Begin", "MplexEmitX86_64Storage",
     "ScoreMeshLeaveARM64Equal", "ScoreMeshLeaveRISCV64CSR", "ScoreMeshLeaveRISCV64Retire",
     "ScoreMeshLeaveRISCV64Transfer",),
    ("GSPushRISCV64Equal", "GSSendGraftARM64Check", "GSSendPruneARM64Check", "GSSendPruneX86_64Read",
     "GSSendSubARM64Check", "GSSendSubX86_64Read", "MeshRemoveRISCV64Entry", "MplexEmitX86_64Spills",
     "ScoreMeshLeaveRISCV64Child", "ScoreMeshLeaveRISCV64Moves",),
    ("GSSendGraftARM64Fill", "GSSendPruneARM64Fill", "GSSendPruneRISCV64Frame",
     "GSSendPruneRISCV64Unique", "GSSendPruneX86_64Check", "GSSendSubARM64Fill",
     "GSSendSubRISCV64Frame", "GSSendSubRISCV64Unique", "GSSendSubX86_64Check",
     "MplexEmitX86_64Invariant", "ScoreMeshLeaveRISCV64Walk",),
    ("GSSendGraftARM64Bytes", "GSSendGraftARM64Trace", "GSSendPruneARM64Bytes",
     "GSSendPruneARM64Trace", "GSSendPruneRISCV64Control", "GSSendPruneRISCV64Delta",
     "GSSendPruneX86_64Fill", "GSSendSubARM64Bytes", "GSSendSubARM64Trace", "GSSendSubRISCV64Control",
     "GSSendSubRISCV64Delta", "GSSendSubX86_64Fill", "MplexEmitX86_64Carry",
     "ScoreMeshLeaveRISCV64Stage",),
    ("GSAnnounceRISCV64Delta", "GSSendGraftARM64Emit", "GSSendGraftARM64Resume",
     "GSSendPruneARM64Emit", "GSSendPruneARM64Resume", "GSSendPruneRISCV64Byte",
     "GSSendPruneRISCV64Spills", "GSSendPruneRISCV64Transfer", "GSSendPruneX86_64Bytes",
     "GSSendPruneX86_64Trace", "GSSendSubARM64Emit", "GSSendSubARM64Resume", "GSSendSubRISCV64Byte",
     "GSSendSubRISCV64Spills", "GSSendSubRISCV64Transfer", "GSSendSubX86_64Bytes",
     "GSSendSubX86_64Trace", "MplexEmitX86_64Observations", "PruneToRISCV64Delta",
     "ScoreMeshLeaveRISCV64Absent", "ScoreMeshLeaveRISCV64Arguments", "ScoreMeshLeaveRISCV64BadFirst",
     "ScoreMeshLeaveRISCV64BadSecond", "ScoreMeshLeaveRISCV64Compare",
     "ScoreMeshLeaveRISCV64Disabled", "ScoreMeshLeaveRISCV64Empty", "ScoreMeshLeaveRISCV64FirstPass",
     "ScoreMeshLeaveRISCV64Invalid", "ScoreMeshLeaveRISCV64LastPass", "ScoreMeshLeaveRISCV64MinusNo",
     "ScoreMeshLeaveRISCV64MinusYes", "ScoreMeshLeaveRISCV64OppositeNo",
     "ScoreMeshLeaveRISCV64OppositeYes", "ScoreMeshLeaveRISCV64Outside",
     "ScoreMeshLeaveRISCV64PlusNo", "ScoreMeshLeaveRISCV64PlusYes", "ScoreMeshLeaveRISCV64Reload",
     "ScoreMeshLeaveRISCV64Restore", "ScoreMeshLeaveRISCV64SetUp", "ScoreMeshLeaveRISCV64Test",
     "ScoreMeshLeaveRISCV64WriteBack", "ScoreMeshLeaveRISCV64Young", "ScoreMeshLeaveRISCV64Zeros",),
    ("GSSendGraftARM64Targets", "GSSendPruneARM64Targets", "GSSendPruneRISCV64Nested",
     "GSSendPruneRISCV64Shifts", "GSSendPruneX86_64Emit", "GSSendPruneX86_64Resume",
     "GSSendSubARM64Targets", "GSSendSubRISCV64Nested", "GSSendSubRISCV64Shifts",
     "GSSendSubX86_64Emit", "GSSendSubX86_64Resume", "MplexEmitX86_64Flags", "PruneToRISCV64Finish",
     "PruneToRISCV64Saved", "PruneToRISCV64Start", "ScoreMeshLeaveRISCV64Start",),
    ("GSSendGraftARM64Key", "GSSendPruneARM64Key", "GSSendPruneRISCV64Congruence",
     "GSSendPruneX86_64Targets", "GSSendSubARM64Key", "GSSendSubRISCV64Congruence",
     "GSSendSubX86_64Targets", "PruneToRISCV64Compute", "PruneToRISCV64Conversion",
     "ScoreMeshLeaveRISCV64Safe", "ScoreMeshLeaveX86_64Memory",),
    ("GSSendGraftARM64Copy", "GSSendPruneARM64Copy", "GSSendPruneRISCV64Held", "GSSendPruneX86_64Key",
     "GSSendSubARM64Copy", "GSSendSubRISCV64Held", "GSSendSubX86_64Key", "PruneToRISCV64Transfer",
     "ScoreMeshLeaveRISCV64Entry", "ScoreMeshLeaveRISCV64Loop", "ScoreMeshLeaveX86_64Absent",
     "ScoreMeshLeaveX86_64Disabled", "ScoreMeshLeaveX86_64Empty", "ScoreMeshLeaveX86_64Met",
     "ScoreMeshLeaveX86_64Outside", "ScoreMeshLeaveX86_64Penalty", "ScoreMeshLeaveX86_64Young",),
    ("GSSendGraftARM64CopyRun", "GSSendPruneARM64CopyRun", "GSSendPruneRISCV64ByteRead",
     "GSSendPruneRISCV64Finish", "GSSendPruneRISCV64Inner", "GSSendPruneRISCV64Outer",
     "GSSendPruneRISCV64Resume", "GSSendPruneRISCV64Start", "GSSendPruneX86_64Copy",
     "GSSendSubARM64CopyRun", "GSSendSubRISCV64ByteRead", "GSSendSubRISCV64Finish",
     "GSSendSubRISCV64Inner", "GSSendSubRISCV64Outer", "GSSendSubRISCV64Resume",
     "GSSendSubRISCV64Start", "GSSendSubX86_64Copy", "PruneToRISCV64Middle",
     "ScoreMeshLeaveRISCV64Decision", "ScoreMeshLeaveRISCV64Storage", "ScoreMeshLeaveX86_64Equal",),
    ("GSSendGraftARM64Queue", "GSSendPruneARM64Backoff", "GSSendPruneARM64Queue",
     "GSSendPruneRISCV64Check", "GSSendPruneRISCV64Emit", "GSSendPruneRISCV64Lengths",
     "GSSendPruneX86_64CopyRun", "GSSendSubARM64Queue", "GSSendSubARM64Supply", "GSSendSubARM64Want",
     "GSSendSubRISCV64Check", "GSSendSubRISCV64Emit", "GSSendSubRISCV64Lengths",
     "GSSendSubX86_64CopyRun", "MeshRemoveX86_64Memory", "ScoreMeshLeaveRISCV64Prepare",),
    ("GSSendGraftARM64Send", "GSSendPruneARM64Send", "GSSendPruneRISCV64Before",
     "GSSendPruneRISCV64Fill", "GSSendPruneRISCV64Read", "GSSendPruneX86_64Backoff",
     "GSSendPruneX86_64Queue", "GSSendSubARM64Send", "GSSendSubRISCV64Before", "GSSendSubRISCV64Fill",
     "GSSendSubRISCV64Read", "GSSendSubX86_64Queue", "GSSendSubX86_64Supply", "GSSendSubX86_64Want",
     "MeshRemoveX86_64Begin", "ScoreMeshLeaveRISCV64Post", "ScoreMeshLeaveRISCV64Select",
     "ScoreMeshLeaveRISCV64Unique",),
    ("GSSendGraftARM64Body", "GSSendPruneARM64Body", "GSSendPruneRISCV64Bound",
     "GSSendPruneRISCV64Write", "GSSendPruneX86_64Send", "GSSendSubARM64Body",
     "GSSendSubRISCV64Bound", "GSSendSubRISCV64Write", "GSSendSubX86_64Send",
     "MeshRemoveX86_64Called", "ScoreMeshLeaveRISCV64Verified",),
    ("GSSendGraftARM64Restore", "GSSendPruneARM64Restore", "GSSendPruneRISCV64Copy",
     "GSSendPruneRISCV64Queue", "GSSendPruneRISCV64Safety", "GSSendPruneX86_64Body",
     "GSSendSubARM64Restore", "GSSendSubRISCV64Copy", "GSSendSubRISCV64Safety", "GSSendSubX86_64Body",
     "MeshRemoveX86_64Data", "ScoreMeshLeaveRISCV64Equal",),
    ("GSSendGraftARM64Equal", "GSSendPruneARM64Equal", "GSSendPruneRISCV64CopyRun",
     "GSSendPruneX86_64Restore", "GSSendSubARM64Equal", "GSSendSubRISCV64CopyRun",
     "GSSendSubX86_64Restore", "MeshRemoveRISCV64Called", "MeshRemoveX86_64Restore",),
    ("GSAnnounceARM64Memory", "GSSendPruneRISCV64Backoff", "GSSendPruneX86_64Equal",
     "GSSendSubRISCV64Options", "GSSendSubX86_64Equal", "MeshRemoveARM64Memory",
     "MeshRemoveRISCV64Data", "MeshRemoveX86_64Equal", "PruneToARM64Memory",),
    ("CtlPruneX86_64Select", "GSAnnounceARM64Again", "GSAnnounceARM64Begin", "GSAnnounceARM64Called",
     "GSAnnounceARM64Middle", "GSAnnounceARM64Restore", "GSAnnounceARM64Test",
     "GSAnnounceX86_64Memory", "GSSendPruneRISCV64Send", "GSSendSubRISCV64Queue",
     "MeshRemoveARM64Begin", "MeshRemoveRISCV64Ready", "PruneToARM64Begin", "PruneToARM64Convert",
     "PruneToARM64Restore", "PruneToX86_64Memory",),
    ("CtlPruneX86_64Invoke", "GSAnnounceARM64Loop", "GSAnnounceX86_64Again", "GSAnnounceX86_64Begin",
     "GSAnnounceX86_64Called", "GSAnnounceX86_64Middle", "GSAnnounceX86_64Restore",
     "GSAnnounceX86_64Test", "GSSendPruneRISCV64Body", "GSSendSubRISCV64Send",
     "MeshRemoveARM64Called", "MeshRemoveRISCV64Finish", "PruneToARM64Middle", "PruneToX86_64Begin",
     "PruneToX86_64Convert", "PruneToX86_64Restore",),
    ("CtlPruneX86_64LeaveFoot", "GSAnnounceARM64Equal", "GSAnnounceX86_64Loop",
     "GSSendPruneRISCV64Equal", "GSSendSubRISCV64Body", "MeshRemoveARM64Data",
     "MeshRemoveRISCV64Equal", "PruneToARM64Called", "PruneToX86_64Middle",),
    ("CtlPruneX86_64Removal", "GSAnnounceX86_64Equal", "GSSendSubRISCV64Equal",
     "MeshRemoveARM64Restore", "PruneToARM64Equal", "PruneToRISCV64Conclude", "PruneToX86_64Called",),
    ("CtlPruneX86_64Leave", "GSAnnounceRISCV64Frame", "MeshRemoveARM64Equal", "PruneToRISCV64Equal",
     "PruneToX86_64Equal",),
    ("GSAnnounceRISCV64Conclude", "GSAnnounceRISCV64Control", "GSAnnounceRISCV64Restore",
     "GSAnnounceRISCV64Saved",),
    ("GSAnnounceRISCV64Again", "GSAnnounceRISCV64Start", "GSAnnounceRISCV64Transfer",),
    ("GSAnnounceRISCV64Test",),
    ("GSAnnounceRISCV64Called",),
    ("GSAnnounceRISCV64Resume",),
    ("GSAnnounceRISCV64Equal",),
)
EXPECTED = (
    ("Models/BackoffSecsRISCV64", "Models/BehaviourPenaltyARM64", "Models/BehaviourPenaltyX86_64",
     "Models/DecayImage", "Models/HandleX86_64", "Models/IdxFindRISCV64", "Models/MplexHeaderX86_64",
     "Models/MsPutRISCV64", "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64",
     "Models/PeerConnsRISCV64", "Models/PeerReleaseRISCV64", "Models/QStreamOfRISCV64",
     "Models/RISCV64FFlags", "Models/ShellSizeRISCV64Call", "Models/TopicTidyRISCV64",
     "Models/VarintGetX86_64", "Models/VarintPutARM64", "Proofs/GsReadyRISCV64Decode",
     "Proofs/ShellSizeRISCV64Scalar", "Proofs/ShellSockaddrARM64Memory", "Reference/AppStream",
     "Reference/BackoffSecs", "Reference/BehaviourPenalty", "Reference/Decay", "Reference/GsReady",
     "Reference/Hash", "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd",
     "Reference/KeepOutbound", "Reference/McArgs", "Reference/McSent", "Reference/MplexHeader",
     "Reference/MsPut", "Reference/MuxRst", "Reference/PBSize", "Reference/PeerOther",
     "Reference/PeerRelease", "Reference/PeerTopicAt", "Reference/QStreamBind",
     "Reference/RandomBlock", "Reference/SeenArgs", "Reference/ShellClock", "Reference/ShellEvent",
     "Reference/ShellLayout", "Reference/TopicAt", "Reference/TopicTidy", "Reference/VarintGet",
     "Requirements/VarintPutX86_64",),
    ("Models/BackoffSecs", "Models/BackoffSecsRISCV64Call", "Models/BehaviourPenaltyRISCV64",
     "Models/DecayRISCV64", "Models/GsReadyARM64", "Models/GsReadyRISCV64Call",
     "Models/GsReadyX86_64", "Models/IdxAddARM64", "Models/McSentX86_64", "Models/MplexHeaderARM64",
     "Models/MsPutX86_64", "Models/MuxRstRISCV64RAM", "Models/PeerOtherX86_64",
     "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64", "Models/RandomBlockPack",
     "Models/ShellClockX86_64Linux", "Models/VarintGet", "Proofs/GsReadyRISCV64Fetch",
     "Proofs/GsReadyRISCV64Steps", "Proofs/HandleX86_64Steps", "Proofs/MplexHeader",
     "Proofs/ShellSizeRISCV64Boundary", "Proofs/TopicTidyRISCV64Decode", "Proofs/VarintGetReference",
     "Reference/ChunkTake", "Reference/GSAlloc", "Reference/GSPush", "Reference/IdxFind",
     "Reference/OnStreamClose", "Reference/Params", "Reference/PbNext", "Reference/PeerEvict",
     "Reference/QStreamOf", "Reference/RandomBelow", "Reference/StreamRemoteFin",
     "Reference/StreamReset", "Reference/TopicFind", "Requirements/BehaviourPenaltyARM64",
     "Requirements/BehaviourPenaltyX86_64", "Requirements/HeapFree", "Requirements/IdLessRISCV64",),
    ("Models/BackoffSecsARM64", "Models/BackoffSecsRISCV64Schedule", "Models/BackoffSecsX86_64",
     "Models/BehaviourPenaltyRISCV64Scalar", "Models/DecayRISCV64Scalar",
     "Models/GsReadyRISCV64Schedule", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64",
     "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PbNextX86_64", "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/RandomBelowARM64", "Models/RandomBlockARM64",
     "Models/RandomBlockMaterial", "Models/TopicFindX86_64", "Proofs/GsReadyRISCV64Boundary",
     "Proofs/MplexHeaderX86_64", "Proofs/TopicTidyRISCV64Steps", "Proofs/VarintGetLoop",
     "Reference/FieldBytes", "Reference/IdxDel", "Reference/MplexEmit", "Reference/QFin",
     "Reference/ScoreDelivery", "Reference/ScoreInvalid", "Reference/ScoreMeshLeave",
     "Reference/SeenFind", "Reference/Shuffle", "Reference/StreamQueue",
     "Requirements/BehaviourPenaltyARM64Equal", "Requirements/BehaviourPenaltyX86_64Equal",
     "Requirements/ChunkTake", "Requirements/GSAlloc", "Requirements/GSPush",
     "Requirements/GsReadyARM64", "Requirements/GsReadyX86_64", "Requirements/KeepOutboundRISCV64",
     "Requirements/MuxRstRISCV64", "Requirements/PbNext", "Requirements/QStreamOfRISCV64",
     "Requirements/StreamRemoteFin", "Requirements/StreamReset",),
    ("Models/GSAllocRISCV64", "Models/GSPushRISCV64", "Models/HeapFreeRISCV64",
     "Models/HeapFreeX86_64", "Models/IdxDelX86_64", "Models/IdxFindRISCV64Schedule",
     "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64", "Models/QFinRISCV64",
     "Models/QStreamOfRISCV64Schedule", "Models/RandomBlockARM64Call", "Models/RandomBlockGeometry",
     "Models/ScoreInvalidRISCV64", "Models/ScoreMeshLeaveRISCV64", "Models/ShuffleARM64",
     "Models/TopicFindX86_64Contract", "Proofs/GsReadyARM64", "Proofs/GsReadyRISCV64Interleavings",
     "Proofs/GsReadyX86_64", "Proofs/MplexHeaderX86_64Concurrency", "Proofs/VarintGetX86_64",
     "Reference/MeshRemove", "Reference/PBVarint", "Requirements/BackoffSecsARM64",
     "Requirements/BackoffSecsRISCV64Equal", "Requirements/BackoffSecsX86_64",
     "Requirements/BehaviourPenaltyRISCV64", "Requirements/DecayRISCV64", "Requirements/FieldBytes",
     "Requirements/GsReadyARM64Equal", "Requirements/GsReadyRISCV64Equal",
     "Requirements/GsReadyX86_64Equal", "Requirements/IdxDel",
     "Requirements/KeepOutboundRISCV64Access", "Requirements/MplexEmit",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/QFinNotify", "Requirements/ScoreDelivery", "Requirements/ScoreInvalid",
     "Requirements/ScoreMeshLeave", "Requirements/StreamQueue",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/MeshRemoveRISCV64", "Models/PbNextX86_64Contract",
     "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/RandomBlockARM64Entry", "Models/RandomBlockBounds", "Models/TopicGetScanX86_64",
     "Proofs/GsReadyARM64Concurrency", "Proofs/GsReadyRISCV64Locality",
     "Proofs/GsReadyX86_64Concurrency", "Proofs/VarintGetX86_64Replay", "Reference/CtlPrune",
     "Reference/PBHead", "Requirements/BackoffSecsARM64Equal", "Requirements/BackoffSecsX86_64Equal",
     "Requirements/BehaviourPenaltyRISCV64Execution", "Requirements/DecayRISCV64Equal",
     "Requirements/IdxFindX86_64Equal", "Requirements/MeshRemove", "Requirements/MplexEmitPrefix",
     "Requirements/MplexHeaderX86_64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/QFin",),
    ("Models/ChunkTakeX86_64", "Models/CtlPruneX86_64", "Models/GSAllocARM64", "Models/GSAllocX86_64",
     "Models/GSPushARM64", "Models/GSPushX86_64", "Models/HeapFreeARM64Path",
     "Models/HeapFreeRISCV64Path", "Models/MeshRemoveARM64", "Models/MeshRemoveX86_64",
     "Models/RandomBelowGeometry", "Models/RandomBlockARM64Trace", "Models/ScoreDeliveryARM64",
     "Models/ScoreDeliveryX86_64", "Models/ScoreMeshLeaveARM64", "Models/ScoreMeshLeaveX86_64",
     "Models/StreamQueueX86_64", "Models/StreamResetARM64", "Models/StreamResetX86_64",
     "Models/TopicGetScanX86_64Contract", "Proofs/GsReadyARM64Equal", "Proofs/GsReadyRISCV64Path",
     "Proofs/GsReadyX86_64Equal", "Proofs/MplexHeaderX86_64Equal", "Proofs/VarintGetX86_64Terminal",
     "Reference/GSRpc", "Reference/PBBytes", "Requirements/BehaviourPenaltyRISCV64Equal",
     "Requirements/CtlPrune", "Requirements/HeapFreeX86_64Equal", "Requirements/MplexEmitMemory",
     "Requirements/PbNextX86_64Equal",),
    ("Models/ChunkTakeX86_64Contract", "Models/CtlPruneBytes", "Models/GSAllocRISCV64Contract",
     "Models/GSPushARM64Contract", "Models/GSPushRISCV64Contract", "Models/GSPushX86_64Contract",
     "Models/GSRpcARM64", "Models/GSRpcRISCV64", "Models/GSRpcX86_64", "Models/PBBytesX86_64",
     "Models/QFinNotifyRISCV64Contract", "Models/RandomBelowBounds",
     "Models/ScoreInvalidRISCV64Contract", "Models/ShuffleGeometry",
     "Models/StreamResetARM64Contract", "Models/StreamResetX86_64Contract",
     "Proofs/GsReadyRISCV64Equal", "Proofs/VarintGetX86_64Payload", "Reference/GSSendGraft",
     "Reference/GSSendPrune", "Reference/GSSendSub", "Requirements/GSRpc",
     "Requirements/HeapFreeARM64Equal", "Requirements/HeapFreeRISCV64Equal",
     "Requirements/MplexEmitCalls", "Requirements/PBBytes", "Requirements/RandomBlockARM64Equal",),
    ("Models/CtlPruneX86_64Contract", "Models/GSAllocARM64Contract", "Models/GSAllocX86_64Contract",
     "Models/GSRpcRISCV64Contract", "Models/GSSendGraftARM64", "Models/GSSendPruneARM64",
     "Models/GSSendPruneRISCV64", "Models/GSSendPruneX86_64", "Models/GSSendSubARM64",
     "Models/GSSendSubRISCV64", "Models/GSSendSubX86_64", "Models/IdxDelX86_64Contract",
     "Models/PBBytesX86_64Contract", "Models/QFinRISCV64Contract", "Models/RandomBelowARM64Trace",
     "Models/ScoreDeliveryARM64Contract", "Models/ScoreDeliveryX86_64Contract",
     "Models/ScoreMeshLeaveARM64Contract", "Models/ScoreMeshLeaveX86_64Contract",
     "Reference/GSAnnounce", "Reference/PruneTo", "Requirements/ChunkTakeX86_64Equal",
     "Requirements/GSAllocRISCV64Equal", "Requirements/GSPushARM64Equal",
     "Requirements/GSPushRISCV64Equal", "Requirements/GSPushX86_64Equal", "Requirements/GSSendGraft",
     "Requirements/GSSendPrune", "Requirements/GSSendSub", "Requirements/MplexEmitReceipts",
     "Requirements/ScoreInvalidRISCV64Equal",),
    ("Models/GSAnnounceARM64", "Models/GSAnnounceRISCV64", "Models/GSAnnounceX86_64",
     "Models/GSRpcARM64Contract", "Models/GSRpcX86_64Contract", "Models/GSSendPruneRISCV64Contract",
     "Models/GSSendSubRISCV64Contract", "Models/IdxDelX86_64Schedule", "Models/MplexEmitX86_64",
     "Models/PruneToARM64", "Models/PruneToRISCV64", "Models/PruneToX86_64",
     "Models/RandomBelowARM64Entry", "Models/ScoreMeshLeaveRISCV64Contract",
     "Reference/OnUnsubscribe", "Requirements/GSAllocARM64Equal", "Requirements/GSAllocX86_64Equal",
     "Requirements/GSAnnounce", "Requirements/GSRpcRISCV64Equal", "Requirements/MplexEmitBoundary",
     "Requirements/PBBytesX86_64Equal", "Requirements/PruneTo",
     "Requirements/ScoreMeshLeaveARM64Equal", "Requirements/ScoreMeshLeaveX86_64Equal",),
    ("Models/GSSendGraftARM64Contract", "Models/GSSendPruneARM64Contract",
     "Models/GSSendPruneX86_64Contract", "Models/GSSendSubARM64Contract",
     "Models/GSSendSubX86_64Contract", "Models/MeshRemoveARM64Contract",
     "Models/MeshRemoveX86_64Contract", "Models/MplexEmitX86_64Segments", "Models/OnUnsubscribeARM64",
     "Models/OnUnsubscribeRISCV64", "Models/OnUnsubscribeX86_64", "Models/StreamQueueX86_64Contract",
     "Requirements/GSRpcARM64Equal", "Requirements/GSRpcX86_64Equal",
     "Requirements/GSSendPruneRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",
     "Requirements/IdxDelX86_64Equal", "Requirements/OnUnsubscribe",
     "Requirements/RandomBelowARM64Equal", "Requirements/ScoreMeshLeaveRISCV64Equal",),
    ("Models/GSAnnounceRISCV64Contract", "Models/GSSendGraftARM64Run", "Models/GSSendPruneARM64Run",
     "Models/GSSendPruneX86_64Run", "Models/GSSendSubARM64Run", "Models/GSSendSubX86_64Run",
     "Models/MeshRemoveRISCV64Contract", "Models/MplexEmitX86_64Trace",
     "Models/OnUnsubscribeARM64Contract", "Models/OnUnsubscribeHistory",
     "Models/OnUnsubscribeX86_64Contract", "Models/PruneToRISCV64Contract",
     "Models/ShuffleARM64Trace", "Models/StreamQueueX86_64Schedule",
     "Requirements/MeshRemoveARM64Equal", "Requirements/MeshRemoveX86_64Equal",),
    ("Models/CtlPruneX86_64Entry", "Models/MplexEmitX86_64Memory", "Models/ShuffleARM64Entry",
     "Requirements/GSAnnounceRISCV64Equal", "Requirements/GSSendGraftARM64Equal",
     "Requirements/GSSendPruneARM64Equal", "Requirements/GSSendPruneX86_64Equal",
     "Requirements/GSSendSubARM64Equal", "Requirements/GSSendSubX86_64Equal",
     "Requirements/MeshRemoveRISCV64Equal", "Requirements/PruneToRISCV64Equal",
     "Requirements/StreamQueueX86_64Equal",),
    ("Models/CtlPruneX86_64Parse", "Models/GSAnnounceARM64Contract",
     "Models/GSAnnounceX86_64Contract", "Models/MplexEmitX86_64Calls",
     "Models/OnUnsubscribeRISCV64Entry", "Models/PruneToARM64Contract",
     "Models/PruneToX86_64Contract", "Models/ShuffleARM64Call",),
    ("Models/CtlPruneX86_64Scan", "Models/MplexEmitX86_64Space", "Models/OnUnsubscribeRISCV64Walk",
     "Requirements/GSAnnounceARM64Equal", "Requirements/GSAnnounceX86_64Equal",
     "Requirements/PruneToARM64Equal", "Requirements/PruneToX86_64Equal",),
    ("Models/CtlPruneX86_64Post", "Models/MplexEmitX86_64Loan", "Models/OnUnsubscribeARM64Entry",
     "Models/OnUnsubscribeRISCV64Parts", "Models/OnUnsubscribeX86_64Entry",),
    ("Models/CtlPruneX86_64Cases", "Models/MplexEmitX86_64Contract", "Models/OnUnsubscribeARM64Walk",
     "Models/OnUnsubscribeRISCV64History", "Models/OnUnsubscribeX86_64Walk",),
    ("Models/CtlPruneX86_64Loop", "Models/OnUnsubscribeARM64Parts",
     "Models/OnUnsubscribeRISCV64Environment", "Models/OnUnsubscribeX86_64Parts",),
    ("Models/CtlPruneX86_64Walk", "Models/OnUnsubscribeARM64History",
     "Models/OnUnsubscribeRISCV64Calls", "Models/OnUnsubscribeX86_64History",),
    ("Models/CtlPruneX86_64Leave", "Models/OnUnsubscribeARM64Environment",
     "Models/OnUnsubscribeX86_64Environment", "Requirements/OnUnsubscribeRISCV64Closing",),
    ("Models/OnUnsubscribeARM64Calls", "Models/OnUnsubscribeX86_64Calls",
     "Requirements/OnUnsubscribeRISCV64Execution",),
    ("Requirements/OnUnsubscribeARM64Closing", "Requirements/OnUnsubscribeRISCV64Equal",
     "Requirements/OnUnsubscribeX86_64Closing",),
    ("Requirements/OnUnsubscribeARM64Execution", "Requirements/OnUnsubscribeX86_64Execution",),
    ("Requirements/OnUnsubscribeARM64Equal", "Requirements/OnUnsubscribeX86_64Equal",),
)
SUBMISSION = (
    ("OnUnsubscribeARM64Steps", "OnUnsubscribeBytes", "OnUnsubscribeRISCV64Steps",
     "OnUnsubscribeX86_64Effects",),
    ("OnUnsubscribeARM64Segments", "OnUnsubscribeGeometry", "OnUnsubscribeRISCV64Fetch",
     "OnUnsubscribeX86_64Steps",),
    ("OnUnsubscribeBuffers", "OnUnsubscribeRISCV64Boundary", "OnUnsubscribeX86_64Segments",),
    ("OnUnsubscribeARM64View", "OnUnsubscribeInput", "OnUnsubscribeRISCV64Memory",
     "OnUnsubscribeX86_64View",),
    ("OnUnsubscribeARM64Begin", "OnUnsubscribeHistory", "OnUnsubscribeRISCV64Ops",
     "OnUnsubscribeX86_64Begin",),
    ("OnUnsubscribeARM64Tracking", "OnUnsubscribeDepartures", "OnUnsubscribeRISCV64Recorded",
     "OnUnsubscribeRISCV64View", "OnUnsubscribeX86_64Tracking",),
    ("OnUnsubscribeARM64Enter", "OnUnsubscribeARM64WalkDifferent", "OnUnsubscribeARM64WalkEndName",
     "OnUnsubscribeARM64WalkExhaust", "OnUnsubscribeARM64WalkInspect", "OnUnsubscribeARM64WalkLaunch",
     "OnUnsubscribeARM64WalkMatch", "OnUnsubscribeARM64WalkMismatch", "OnUnsubscribeARM64WalkSkip",
     "OnUnsubscribeARM64WalkUnused", "OnUnsubscribeRISCV64Branch", "OnUnsubscribeX86_64Enter",
     "OnUnsubscribeX86_64WalkDifferent", "OnUnsubscribeX86_64WalkEndName",
     "OnUnsubscribeX86_64WalkExhaust", "OnUnsubscribeX86_64WalkInspect",
     "OnUnsubscribeX86_64WalkLaunch", "OnUnsubscribeX86_64WalkMatch",
     "OnUnsubscribeX86_64WalkMismatch", "OnUnsubscribeX86_64WalkSkip",
     "OnUnsubscribeX86_64WalkUnused",),
    ("OnUnsubscribeARM64Search", "OnUnsubscribeRISCV64Flow", "OnUnsubscribeX86_64Search",),
    ("OnUnsubscribeARM64Select", "OnUnsubscribeRISCV64Begin", "OnUnsubscribeRISCV64Jump",
     "OnUnsubscribeX86_64Select",),
    ("OnUnsubscribeARM64Flag", "OnUnsubscribeRISCV64Tracking", "OnUnsubscribeX86_64Flag",),
    ("OnUnsubscribeARM64Fill", "OnUnsubscribeRISCV64Enter", "OnUnsubscribeRISCV64WalkDifferent",
     "OnUnsubscribeRISCV64WalkEndName", "OnUnsubscribeRISCV64WalkExhaust",
     "OnUnsubscribeRISCV64WalkInspect", "OnUnsubscribeRISCV64WalkLaunch",
     "OnUnsubscribeRISCV64WalkMatch", "OnUnsubscribeRISCV64WalkMismatch",
     "OnUnsubscribeRISCV64WalkSkip", "OnUnsubscribeRISCV64WalkUnused", "OnUnsubscribeX86_64Fill",),
    ("OnUnsubscribeARM64Column", "OnUnsubscribeRISCV64Search", "OnUnsubscribeX86_64Column",),
    ("OnUnsubscribeARM64Limits", "OnUnsubscribeRISCV64Select", "OnUnsubscribeX86_64Limits",),
    ("OnUnsubscribeARM64Position", "OnUnsubscribeRISCV64Flag", "OnUnsubscribeX86_64Position",),
    ("OnUnsubscribeARM64Pruning", "OnUnsubscribeARM64Restore", "OnUnsubscribeARM64Sending",
     "OnUnsubscribeARM64Shield", "OnUnsubscribeARM64VisitAdvance", "OnUnsubscribeARM64VisitEnd",
     "OnUnsubscribeARM64VisitSkip", "OnUnsubscribeARM64VisitTake", "OnUnsubscribeRISCV64Fill",
     "OnUnsubscribeX86_64Pruning", "OnUnsubscribeX86_64Restore", "OnUnsubscribeX86_64Sending",
     "OnUnsubscribeX86_64Shield", "OnUnsubscribeX86_64VisitAdvance", "OnUnsubscribeX86_64VisitEnd",
     "OnUnsubscribeX86_64VisitSkip", "OnUnsubscribeX86_64VisitTake",),
    ("OnUnsubscribeARM64AnnounceCall", "OnUnsubscribeARM64PruneCall", "OnUnsubscribeARM64Release",
     "OnUnsubscribeARM64Removing", "OnUnsubscribeARM64Retain", "OnUnsubscribeRISCV64Column",
     "OnUnsubscribeX86_64AnnounceCall", "OnUnsubscribeX86_64PruneCall", "OnUnsubscribeX86_64Release",
     "OnUnsubscribeX86_64Removing", "OnUnsubscribeX86_64Retain",),
    ("OnUnsubscribeARM64Recover", "OnUnsubscribeARM64RemoveCall", "OnUnsubscribeRISCV64Limits",
     "OnUnsubscribeX86_64Recover", "OnUnsubscribeX86_64RemoveCall",),
    ("OnUnsubscribeARM64Loop", "OnUnsubscribeRISCV64Position", "OnUnsubscribeX86_64Loop",),
    ("OnUnsubscribeARM64Complete", "OnUnsubscribeRISCV64Pruning", "OnUnsubscribeRISCV64Restore",
     "OnUnsubscribeRISCV64Sending", "OnUnsubscribeRISCV64Shield", "OnUnsubscribeRISCV64VisitAdvance",
     "OnUnsubscribeRISCV64VisitEnd", "OnUnsubscribeRISCV64VisitSkip", "OnUnsubscribeRISCV64VisitTake",
     "OnUnsubscribeX86_64Complete",),
    ("OnUnsubscribeARM64Unique", "OnUnsubscribeRISCV64AnnounceCall", "OnUnsubscribeRISCV64PruneCall",
     "OnUnsubscribeRISCV64Release", "OnUnsubscribeRISCV64Removing", "OnUnsubscribeRISCV64Retain",
     "OnUnsubscribeX86_64Unique",),
    ("OnUnsubscribeARM64Trace", "OnUnsubscribeRISCV64Recover", "OnUnsubscribeRISCV64RemoveCall",
     "OnUnsubscribeX86_64Trace",),
    ("OnUnsubscribeARM64Bounds", "OnUnsubscribeRISCV64Loop", "OnUnsubscribeX86_64Bounds",),
    ("OnUnsubscribeARM64Equal", "OnUnsubscribeRISCV64Complete", "OnUnsubscribeX86_64Equal",),
    ("OnUnsubscribeRISCV64Unique",),
    ("OnUnsubscribeRISCV64Trace",),
    ("OnUnsubscribeRISCV64Bounds",),
    ("OnUnsubscribeRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.OnUnsubscribe" then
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
    if len(prior) != 10918:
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
        filename = f"OnUnsubscribe{isa}Equal"
        prefix = f"Libp2p.OnUnsubscribe.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="on-unsubscribe-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
