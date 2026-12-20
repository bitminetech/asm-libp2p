#!/usr/bin/env python3
"""Check the Gossipsub subscription handling Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/rpc-sub")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "c243fc789c2a274768044a227f9381eb8adba8e3"
PRIOR_CANDIDATE = "c214bc06a97dd6ee1d8d8e7628835154d0195f40"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Control", "BehaviourPenaltyRISCV64Decode", "BehaviourPenaltyRounding",
     "BehaviourPenaltyX86_64Steps", "CheckAddrRISCV64Decode", "DecayRISCV64Control",
     "DecayRISCV64Decode", "DecayRISCV64Expansion", "DecayRISCV64Numerics", "DecayRISCV64Shift",
     "DecayRounding", "GSAllocARM64Steps", "GSAllocRISCV64Decode", "GSAllocReference",
     "GSPushARM64Steps", "GSPushFields", "GSPushRISCV64Decode", "GSRpcARM64Steps",
     "GSRpcRISCV64Decode", "GSSendGraftARM64Steps", "GSSendSubRISCV64Decode",
     "GossipOutReadyRISCV64Decode", "HashARM64Steps", "HashRISCV64Decode", "HashRISCV64Interleavings",
     "HashX86_64Steps", "HeapFreeARM64Steps", "HeapFreeMetadata", "HeapFreeRISCV64Decode",
     "HeapFreeRISCV64Unique", "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps",
     "IdxAddReduction", "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings",
     "IdxFindReference", "IdxFindX86_64Steps", "KeepOutboundPlan", "KeepOutboundRISCV64Decode",
     "KeepOutboundReference", "ListOutboundRISCV64Decode", "ListOutboundRISCV64Interleavings",
     "MeshRemoveARM64Steps", "MeshRemoveRISCV64Steps", "MplexEmitBounds", "MplexEmitMemory",
     "MsPutRISCV64Decode", "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps",
     "MuxRstRISCV64Decode", "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings",
     "OnStreamCloseReference", "OnStreamCloseX86_64Steps", "PbNextRISCV64Decode", "PbNextReference",
     "PeerConnsRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerOtherX86_64Steps", "PeerReleaseReference", "PeerTopicRISCV64Decode", "PeerTopicReference",
     "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QFinRISCV64Decode",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags", "RandomBelowNumber",
     "RandomBlockReference", "ScoreDeliveryARM64Steps", "ScoreDeliveryReference",
     "ScoreInvalidRISCV64Decode", "ScoreInvalidReference", "ScoreMeshLeaveARM64Steps",
     "ScoreMeshLeaveRISCV64Decode0", "ScoreMeshLeaveRISCV64Decode1", "ScoreMeshLeaveRISCV64Decode2",
     "ScoreMeshLeaveRISCV64Decode3", "ScoreMeshLeaveRISCV64Decode4", "ScoreMeshLeaveRISCV64Decode5",
     "ScoreMeshLeaveRISCV64Decode6", "ScoreMeshLeaveRISCV64Decode7", "ScoreMeshLeaveRISCV64Decode8",
     "ScoreMeshLeaveRISCV64Decode9", "ShellClockX86_64LinuxEffect", "ShellLayoutReference",
     "ShuffleOrder", "StreamAppendARM64Steps", "StreamFreeRISCV64Decode", "StreamFreeRISCV64Timing",
     "StreamFreeReference", "StreamResetRISCV64Decode", "TopicFindRISCV64Decode",
     "TopicFindRISCV64Interleavings", "TopicFindReference", "TopicFindX86_64Steps",),
    ("BehaviourPenaltyRISCV64Fetch", "BehaviourPenaltyRISCV64Jam", "BehaviourPenaltyRISCV64Normalize",
     "BehaviourPenaltyRISCV64PublicTrace", "BehaviourPenaltyRISCV64SumNormalize",
     "BehaviourPenaltyUnits", "CheckAddrRISCV64Fetch", "ChunkTakeX86_64Effects", "DecayARM64Rounding",
     "DecayRISCV64Fetch", "DecayRISCV64Retire", "DecayRISCV64Tininess", "DecayX86_64Rounding",
     "FieldBytesReference", "GSAllocARM64Segments", "GSAllocRISCV64Fetch", "GSAllocRISCV64Unique",
     "GSAllocX86_64Effects", "GSPushARM64Segments", "GSPushRISCV64Fetch", "GSPushRISCV64Unique",
     "GSRpcARM64Segments", "GSRpcRISCV64Fetch", "GSSendGraftARM64Segments", "GSSendSubRISCV64Fetch",
     "GossipOutReadyRISCV64Fetch", "HashARM64", "HashARM64Concurrency", "HashRISCV64Fetch",
     "HashX86_64", "HashX86_64Concurrency", "HeapFreeARM64Segments", "HeapFreeFields",
     "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxDelReference",
     "IdxDelX86_64Effects", "IdxFindBounds", "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps",
     "IdxFindX86_64Locality", "IdxFindX86_64Segments", "KeepOutboundCursor",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "McSentX86_64Steps",
     "MeshRemoveARM64Segments", "MeshRemoveRISCV64Fetch", "MeshRemoveX86_64Effects",
     "MplexEmitSchedule", "MplexEmitX86_64Agree", "MplexEmitX86_64Effects", "MsPutRISCV64Fetch",
     "MsPutRISCV64Steps", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch",
     "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments", "PbNextRISCV64Fetch",
     "PbNextX86_64Steps", "PeerConnsRISCV64Steps", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "PeerTopicRISCV64Fetch", "PeerTopicRISCV64Unique",
     "PeerTopicX86_64Steps", "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch",
     "RandomBlockPack", "ScoreDeliveryX86_64Steps", "ScoreInvalidRISCV64Fetch",
     "ScoreInvalidRISCV64Unique", "ScoreMeshLeaveRISCV64Decode", "ScoreMeshLeaveX86_64Steps",
     "SeenFindReference", "ShellLayoutARM64Steps", "StreamFreeRISCV64Fetch",
     "StreamQueueX86_64Effects", "StreamResetRISCV64Fetch", "StreamResetRISCV64Unique",
     "TopicFindBounds", "TopicFindRISCV64Fetch", "TopicFindRISCV64Steps", "TopicFindX86_64Locality",
     "TopicFindX86_64Segments",),
    ("BehaviourPenaltyARM64Dyadic", "BehaviourPenaltyRISCV64AlignmentMath",
     "BehaviourPenaltyRISCV64CountRound", "BehaviourPenaltyRISCV64Finish",
     "BehaviourPenaltyRISCV64Retire", "CheckAddrRISCV64Steps", "ChunkTakeX86_64Steps",
     "CtlPruneReference", "DecayRISCV64Boundary", "DecayRISCV64Scalar", "DecayX86_64Encoding",
     "GSAllocX86_64Part0", "GSAllocX86_64Part1", "GSAllocX86_64Part2", "HashARM64Equal",
     "HashRISCV64Boundary", "HashX86_64Equal", "HeapFreeWords", "HeapFreeX86_64Effect",
     "IdLessRISCV64Boundary", "IdxDelBounds", "IdxDelX86_64Part0", "IdxDelX86_64Part1",
     "IdxDelX86_64Part2", "IdxFindARM64Steps", "IdxFindAccess", "IdxFindRISCV64RAM",
     "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "KeepOutboundWalk", "ListOutboundRISCV64Boundary",
     "ListOutboundRISCV64Steps", "MeshRemoveX86_64Steps", "MplexEmitCompose", "MplexEmitReceipts",
     "MplexEmitX86_64Reserve", "MplexEmitX86_64Step0", "MplexEmitX86_64Step112",
     "MplexEmitX86_64Step128", "MplexEmitX86_64Step144", "MplexEmitX86_64Step16",
     "MplexEmitX86_64Step160", "MplexEmitX86_64Step32", "MplexEmitX86_64Step48",
     "MplexEmitX86_64Step64", "MplexEmitX86_64Step80", "MplexEmitX86_64Step96", "MsPutRISCV64RAM",
     "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps",
     "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready", "PbNextX86_64Segments",
     "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps", "PeerTopicX86_64Segments",
     "QEventRISCV64Boundary", "QEventRISCV64Steps", "QStreamOfRISCV64Boundary",
     "QStreamOfRISCV64Steps", "RandomBlockARM64Call", "RandomBlockMaterial",
     "ScoreDeliveryX86_64Segments", "ScoreInvalidRISCV64Deterministic", "ScoreMeshLeaveRISCV64Fetch",
     "ScoreMeshLeaveX86_64Segments", "StreamQueueX86_64Steps", "TopicFindARM64Steps",
     "TopicFindAccess", "TopicFindRISCV64RAM", "TopicFindX86_64Loop", "TopicFindX86_64Schedule",),
    ("BehaviourPenaltyARM64AddAlignment", "BehaviourPenaltyARM64Sticky",
     "BehaviourPenaltyRISCV64CountPath", "BehaviourPenaltyRISCV64RoundLeaf",
     "BehaviourPenaltyRISCV64Scalar", "BehaviourPenaltyX86_64Conversion", "ChunkTakeX86_64Segments",
     "CtlPruneGeometry", "DecayRISCV64Fields", "DecayRISCV64Public", "DecayRISCV64Registers",
     "DecayRISCV64Segments", "DecayRISCV64Threshold", "GSAllocRISCV64Boundary", "GSAllocWords",
     "GSAllocX86_64Steps", "GSPushRISCV64Boundary", "GSRpcRISCV64Boundary",
     "GSSendSubRISCV64Boundary", "GossipOutReadyRISCV64Boundary", "HashRISCV64Support",
     "HeapFreeRISCV64Boundary", "HeapFreeX86_64Steps0", "HeapFreeX86_64Steps1",
     "HeapFreeX86_64Steps2", "IdLessRISCV64Support", "IdxDelX86_64Length", "IdxDelX86_64Steps",
     "IdxFindARM64Frame", "IdxFindARM64Schedule", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes",
     "KeepOutboundSearch", "ListOutboundRISCV64", "MeshRemoveX86_64Segments", "MplexEmitMove",
     "MplexEmitX86_64Group0", "MplexEmitX86_64Group112", "MplexEmitX86_64Group128",
     "MplexEmitX86_64Group144", "MplexEmitX86_64Group16", "MplexEmitX86_64Group160",
     "MplexEmitX86_64Group32", "MplexEmitX86_64Group48", "MplexEmitX86_64Group64",
     "MplexEmitX86_64Group80", "MplexEmitX86_64Group96", "MplexEmitX86_64Transfer",
     "MsPutRISCV64Boundary", "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary",
     "PbNextARM64Steps", "PbNextRISCV64Boundary", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "PeerTopicARM64Steps", "PeerTopicRISCV64Boundary", "QEventRISCV64Support", "QFinRISCV64Boundary",
     "QStreamOfRISCV64Support", "RandomBlockGeometry", "ScoreInvalidRISCV64Boundary",
     "ScoreMeshLeaveRISCV64Round", "SeenFindTransport", "StreamFreeRISCV64Boundary",
     "StreamQueueX86_64Segments", "StreamResetFields", "StreamResetRISCV64Boundary",
     "TopicFindARM64Frame", "TopicFindARM64Schedule", "TopicFindRISCV64Boundary",
     "TopicFindX86_64Bytes",),
    ("BehaviourPenaltyARM64Far", "BehaviourPenaltyRISCV64AlignWord",
     "BehaviourPenaltyRISCV64Arithmetic", "BehaviourPenaltyRISCV64Boundary",
     "BehaviourPenaltyRISCV64Registers", "BehaviourPenaltyX86_64AddRound", "ChunkTakeFields",
     "CtlPruneBuffers", "DecayRISCV64Normalize", "DecayRISCV64Refine", "DecayRISCV64RoundBits",
     "DecayRISCV64Scan", "DecayRISCV64Special", "GSAllocRISCV64Safe", "GSAllocX86_64Segments",
     "GSRpcWords", "HashRISCV64", "HeapFreeX86_64Steps", "IdLessRISCV64", "IdxDelX86_64Segments",
     "IdxFindARM64Loop", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse", "KeepOutboundLoops",
     "KeepOutboundRISCV64Boundary", "MplexEmitX86_64Steps", "MsPutRISCV64Locality",
     "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality", "PbNextARM64Segments",
     "PeerReleaseARM64Loop", "PeerTopicARM64Segments", "RandomBlockARM64Grants", "RandomBlockBounds",
     "StreamQueueReference", "StreamResetView", "TopicFindARM64Loop", "TopicFindRISCV64Locality",
     "TopicFindX86_64Traverse",),
    ("BehaviourPenaltyARM64Add", "BehaviourPenaltyRISCV64AlignPath", "BehaviourPenaltyRISCV64Refine",
     "BehaviourPenaltyRISCV64RoundedPath", "BehaviourPenaltyX86_64AddAlign", "CtlPruneAddress",
     "DecayRISCV64Finite", "DecayRISCV64Quantum", "DecayRISCV64Schedule", "GSRpcEdits", "GSRpcLimits",
     "HashRISCV64Equal", "HeapFreeX86_64Segments", "IdxFindARM64Bytes", "IdxFindRISCV64Path",
     "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "KeepOutboundSimulation", "MplexEmitFits",
     "MplexEmitX86_64Segments", "MsPutRISCV64Path", "OnStreamCloseRISCV64Path",
     "PeerReleaseARM64Call", "RandomBelowARM64Fetch", "RandomBlockARM64Fetch",
     "RandomBlockARM64Strict", "RandomBlockLocals", "ScoreDeliveryARM64Segments",
     "ScoreMeshLeaveARM64Segments", "ShuffleARM64Fetch", "StreamResetTrailer", "TopicFindARM64Bytes",
     "TopicFindRISCV64Path", "TopicFindX86_64Call",),
    ("BehaviourPenaltyRISCV64Fields", "BehaviourPenaltyRISCV64FinitePath",
     "BehaviourPenaltyRISCV64Schedule", "BehaviourPenaltyRISCV64Sort", "BehaviourPenaltyX86_64Add",
     "DecayRISCV64Discard", "DecayRISCV64Invariants", "GSSendExtWords", "GSSendGraftWords",
     "GSSendSubWords", "IdxFindARM64Traverse", "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar",
     "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsPutRISCV64Observations",
     "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar",
     "PeerReleaseARM64Equal", "RandomBelowARM64Steps", "RandomBelowGeometry", "RandomBlockARM64Steps",
     "ScoreDeliveryARM64Number", "TopicFindARM64Traverse", "TopicFindRISCV64Observations",
     "TopicFindRISCV64Scalar", "TopicFindX86_64Equal",),
    ("BehaviourPenaltyRISCV64Entry", "BehaviourPenaltyRISCV64FiniteReference",
     "BehaviourPenaltyRISCV64Invariants", "DecayRISCV64Loads", "DecayRISCV64Pack", "DecayRISCV64Tail",
     "GSSendGraftSpan", "GSSendSubSpan", "GossipOutReadyReference", "IdxFindARM64Call",
     "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access", "MsPutRISCV64Branches", "MsPutRISCV64Ops",
     "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",
     "RandomBelowARM64Round", "RandomBelowFrame", "RandomBlockARM64Save", "ScoreDeliveryARM64Min",
     "ScoreDeliveryX86_64Number", "ScoreMeshLeaveRISCV64Align", "TopicFindARM64Call",
     "TopicFindRISCV64Ops",),
    ("BehaviourPenaltyRISCV64Loads", "BehaviourPenaltyRISCV64Numeric", "BehaviourPenaltyRISCV64Tail",
     "DecayRISCV64Middle", "DecayRISCV64RoundMath", "GSAllocARM64Memory", "GSAllocRISCV64Memory",
     "GSPushRISCV64Memory", "GSRpcRISCV64Memory", "GSSendSubRISCV64Memory",
     "GossipOutReadyRISCV64Memory", "HeapFreeARM64Memory", "HeapFreeRISCV64Memory",
     "IdxDelX86_64Memory", "IdxFindARM64Equal", "KeepOutboundRISCV64Memory", "MsPutRISCV64Store",
     "OnStreamCloseRISCV64Return", "PbNextARM64Memory", "PbNextRISCV64Memory", "PbNextX86_64Memory",
     "PeerEvictARM64Setup", "PeerEvictX86_64Setup", "PeerTopicARM64Memory", "PeerTopicRISCV64Memory",
     "PeerTopicX86_64Memory", "QFinRISCV64Ops", "RandomBelowARM64Loop", "RandomBelowStore",
     "RandomBlockARM64Prefix", "ScoreDeliveryARM64Found", "ScoreDeliveryX86_64Found",
     "ScoreDeliveryX86_64Min", "ScoreInvalidRISCV64Ops", "ScoreMeshLeaveRISCV64Finite",
     "ScoreRejectedRISCV64CounterTail", "ShuffleGeometry", "StreamFreeRISCV64Memory",
     "StreamResetRISCV64Memory", "TopicFindARM64Equal", "TopicFindRISCV64Store",),
    ("BehaviourPenaltyRISCV64Middle", "DecayRISCV64Nonzero", "GSAllocARM64Back", "GSAllocARM64Safe",
     "GSAllocRISCV64Ops", "GSAllocX86_64Memory", "GSPushRISCV64Ops", "GSRpcRISCV64Ops",
     "GSSendSubRISCV64Ops", "GossipOutReadyRISCV64Ops", "HeapFreeARM64ABI", "HeapFreeARM64Entry",
     "HeapFreeARM64Flags", "HeapFreeARM64Probe", "HeapFreeARM64Top", "HeapFreeRISCV64Ops",
     "HeapFreeX86_64Memory", "IdxDelX86_64Frame", "KeepOutboundRISCV64BranchOps",
     "KeepOutboundRISCV64Move", "KeepOutboundRISCV64Spill", "MsPutRISCV64Return",
     "OnStreamCloseRISCV64Ops", "PbNextARM64Invariant", "PbNextRISCV64Ops", "PbNextX86_64Invariant",
     "PeerEvictARM64Unique", "PeerEvictARM64Visit", "PeerTopicARM64One", "PeerTopicRISCV64Ops",
     "PeerTopicX86_64One", "RandomBlockARM64Jump", "ScoreDeliveryARM64Memory",
     "ScoreDeliveryX86_64Memory", "ScoreInvalidRISCV64Recorded", "ScoreMeshLeaveRISCV64Flow",
     "ShuffleSwap", "StreamFreeRISCV64Ops", "StreamResetRISCV64Ops", "TopicFindRISCV64Return",),
    ("BehaviourPenaltyRISCV64Call", "DecayRISCV64Call", "GSAllocARM64Advance",
     "GSAllocARM64Exhausted", "GSAllocARM64Finish", "GSAllocARM64Grow", "GSAllocARM64Init",
     "GSAllocARM64Ready", "GSAllocARM64Split", "GSAllocARM64Start", "GSAllocARM64Take",
     "GSAllocARM64TakeNext", "GSAllocARM64Toolarge", "GSAllocRISCV64Recorded", "GSAllocX86_64Back",
     "GSAllocX86_64Safe", "GSPushRISCV64Recorded", "GSRpcRISCV64Recorded", "GSSendSubRISCV64Recorded",
     "GossipOutReadyRISCV64Recorded", "HeapFreeARM64Detach00", "HeapFreeARM64Detach01",
     "HeapFreeARM64Detach10", "HeapFreeARM64Detach11", "HeapFreeARM64Insert0", "HeapFreeARM64Insert1",
     "HeapFreeARM64Setup", "HeapFreeRISCV64Recorded", "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1",
     "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1", "HeapFreeX86_64Leave", "HeapFreeX86_64Parts",
     "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1", "HeapFreeX86_64Setup", "HeapFreeX86_64Top0",
     "HeapFreeX86_64Top1", "IdxDelX86_64Init", "IdxDelX86_64Rounds", "KeepOutboundRISCV64Saved",
     "MsPutRISCV64Loop", "PbNextARM64Advance", "PbNextARM64Enter", "PbNextARM64Exit",
     "PbNextARM64FixedLast", "PbNextARM64FixedMore", "PbNextARM64Integer", "PbNextARM64Narrow",
     "PbNextARM64NarrowShort", "PbNextARM64NoInput", "PbNextARM64Overflow", "PbNextARM64Oversize",
     "PbNextARM64Short", "PbNextARM64Slice", "PbNextARM64Start", "PbNextARM64Tenth",
     "PbNextARM64Terminal", "PbNextARM64Unknown", "PbNextARM64Wide", "PbNextARM64WideShort",
     "PbNextARM64WireBytes", "PbNextARM64WireZero", "PbNextARM64Zero", "PbNextRISCV64Recorded",
     "PbNextX86_64Advance", "PbNextX86_64Enter", "PbNextX86_64Exit", "PbNextX86_64FixedLast",
     "PbNextX86_64FixedMore", "PbNextX86_64Integer", "PbNextX86_64Narrow", "PbNextX86_64NarrowShort",
     "PbNextX86_64NoInput", "PbNextX86_64Overflow", "PbNextX86_64Oversize", "PbNextX86_64Short",
     "PbNextX86_64Slice", "PbNextX86_64Start", "PbNextX86_64Tenth", "PbNextX86_64Terminal",
     "PbNextX86_64Unknown", "PbNextX86_64Wide", "PbNextX86_64WideShort", "PbNextX86_64WireBytes",
     "PbNextX86_64WireZero", "PbNextX86_64Zero", "PeerEvictARM64Dispatch", "PeerTopicARM64Loop",
     "PeerTopicRISCV64Recorded", "PeerTopicX86_64Loop", "RandomBlockARM64Tail",
     "ScoreInvalidRISCV64Branch", "ScoreMeshLeaveRISCV64HiddenSteps", "ScoreMeshLeaveRISCV64NanSteps",
     "ScoreMeshLeaveRISCV64PackSteps", "ScoreMeshLeaveRISCV64ShiftSteps",
     "ScoreMeshLeaveRISCV64SplitSteps", "ScoreMeshLeaveRISCV64SumSteps",
     "ScoreRejectedRISCV64CounterCall", "ShuffleRound", "StreamFreeRISCV64Recorded",
     "StreamResetRISCV64Recorded", "TopicFindRISCV64Setup",),
    ("BehaviourPenaltyRISCV64Equal", "DecayRISCV64Equal", "GSAllocARM64Equal", "GSAllocRISCV64Branch",
     "GSAllocX86_64Advance", "GSAllocX86_64Exhausted", "GSAllocX86_64Finish", "GSAllocX86_64Grow",
     "GSAllocX86_64Init", "GSAllocX86_64Ready", "GSAllocX86_64Split", "GSAllocX86_64Start",
     "GSAllocX86_64Take", "GSAllocX86_64TakeNext", "GSAllocX86_64Toolarge", "HeapFreeARM64Walk",
     "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar", "HeapFreeX86_64Detach00",
     "HeapFreeX86_64Detach01", "HeapFreeX86_64Detach10", "HeapFreeX86_64Detach11",
     "HeapFreeX86_64Promote", "IdxDelX86_64Bytes", "KeepOutboundRISCV64Data", "MsPutRISCV64Setup",
     "PbNextARM64Execution", "PbNextRISCV64Delta", "PbNextX86_64Execution", "PeerEvictARM64Call",
     "PeerTopicARM64Setup", "PeerTopicRISCV64Branch", "PeerTopicX86_64Setup",
     "RandomBlockARM64Verified", "ScoreMeshLeaveRISCV64Pack", "ScoreMeshLeaveRISCV64Shift",
     "ShufflePass", "StreamFreeRISCV64Delta", "StreamResetRISCV64Branch", "TopicFindRISCV64Iteration",),
    ("GSAllocX86_64Equal", "GSRpcARM64Memory", "HeapFreeARM64Equal", "HeapFreeRISCV64Loop",
     "HeapFreeX86_64Walk", "IdxDelX86_64Hash", "KeepOutboundRISCV64Restore", "MsPutRISCV64Call",
     "PbNextARM64Equal", "PbNextX86_64Equal", "PeerEvictARM64Finish", "PeerTopicARM64Equal",
     "PeerTopicRISCV64Control", "PeerTopicX86_64Equal", "RandomBlockARM64Equal",
     "ScoreDecayRISCV64RegisterFile", "ScoreMeshLeaveRISCV64Normalize", "ShuffleAccess",
     "TopicFindRISCV64Loop",),
    ("GSPushARM64Memory", "GSRpcARM64Read", "HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1",
     "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00",
     "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11",
     "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0",
     "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0",
     "HeapFreeRISCV64Top1", "HeapFreeX86_64Equal", "IdxDelX86_64Start", "KeepOutboundRISCV64Return",
     "MsPutRISCV64Equal", "PeerEvictARM64Safety", "PeerTopicRISCV64Ready", "RandomBelowARM64Reads",
     "ScoreMeshLeaveRISCV64Arithmetic", "ShuffleARM64Writes", "TopicFindRISCV64Call",),
    ("ChunkTakeX86_64Memory", "GSAllocRISCV64Ready", "GSPushARM64Setup", "GSRpcARM64Init",
     "HeapFreeRISCV64Walk", "IdxDelX86_64Probe", "KeepOutboundRISCV64Control", "PeerEvictARM64Equal",
     "PeerTopicRISCV64Finish", "PeerTopicRISCV64Safe", "RandomBelowARM64Child",
     "ScoreMeshLeaveRISCV64Unpack", "TopicFindRISCV64Equal",),
    ("ChunkTakeX86_64Setup", "GSAllocRISCV64Control", "GSPushARM64Call", "GSRpcARM64Lengths",
     "HeapFreeRISCV64Finish", "IdxDelX86_64Occupied", "KeepOutboundRISCV64Branch",
     "PeerTopicRISCV64Byte", "PeerTopicRISCV64Setup", "PeerTopicRISCV64Short",
     "RandomBelowARM64Grants", "ScoreMeshLeaveRISCV64Nan",),
    ("ChunkTakeX86_64Call", "GSAllocRISCV64Frame", "GSPushARM64Restore", "GSRpcARM64Before",
     "HeapFreeRISCV64Safety", "IdxDelX86_64Finish", "IdxDelX86_64Jumps",
     "KeepOutboundRISCV64LoopState", "PeerTopicRISCV64Loop", "RandomBelowARM64Start",
     "ScoreMeshLeaveRISCV64Add",),
    ("ChunkTakeX86_64Restore", "GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted",
     "GSAllocRISCV64Finish", "GSAllocRISCV64Grow", "GSAllocRISCV64Init", "GSAllocRISCV64Large",
     "GSAllocRISCV64Select", "GSAllocRISCV64Split", "GSAllocRISCV64Start", "GSAllocRISCV64Take",
     "GSAllocRISCV64TakeNext", "GSPushARM64Probe", "GSRpcARM64Call", "HeapFreeRISCV64Equal",
     "IdxDelX86_64Advance", "KeepOutboundRISCV64CellOps", "PeerTopicRISCV64Equal",
     "RandomBelowARM64Setup",),
    ("ChunkTakeX86_64Held", "GSAllocRISCV64Equal", "GSPushARM64Tag", "GSPushRISCV64Frame",
     "GSRpcARM64Resume", "IdxDelX86_64Move", "RandomBelowARM64Tail", "ScoreInvalidRISCV64Finish",
     "StreamResetRISCV64Frame",),
    ("ChunkTakeX86_64Start", "GSPushARM64Peer", "GSPushRISCV64Finish", "GSPushRISCV64Transfer",
     "GSRpcARM64Check", "GSRpcRISCV64Frame", "GSRpcRISCV64Unique", "IdxDelX86_64Sides",
     "RandomBelowARM64Covered", "ScoreInvalidRISCV64Absent", "ScoreInvalidRISCV64Disabled",
     "ScoreInvalidRISCV64Empty", "ScoreInvalidRISCV64Found", "StreamResetRISCV64Setup",),
    ("ChunkTakeX86_64Copy", "GSPushARM64Size", "GSPushRISCV64Nested", "GSRpcARM64Bytes",
     "GSRpcRISCV64Control", "GSRpcRISCV64Delta", "GSRpcRISCV64Transfer", "IdxDelX86_64Choose",
     "RandomBelowARM64Verified", "ScoreInvalidRISCV64Safe", "ScoreRejectedRISCV64CounterAbsent",
     "ScoreRejectedRISCV64CounterDisabled", "ScoreRejectedRISCV64CounterEmpty",
     "StreamResetRISCV64Transfer",),
    ("ChunkTakeX86_64Loop", "GSPushARM64Gates", "GSPushRISCV64Control", "GSRpcARM64Emit",
     "GSRpcRISCV64Byte", "GSRpcRISCV64Spills", "IdxDelX86_64Traverse", "RandomBelowARM64Equal",
     "ScoreInvalidRISCV64Equal", "StreamResetRISCV64Test",),
    ("ChunkTakeX86_64Book", "GSPushARM64Release", "GSPushRISCV64Read", "GSRpcARM64Key",
     "GSRpcRISCV64Nested", "GSRpcRISCV64Read", "GSRpcRISCV64Shifts", "IdxDelX86_64Verify",
     "ScoreRejectedRISCV64CounterSkip", "ShuffleARM64Block", "StreamResetRISCV64Enter",
     "StreamResetRISCV64Finish",),
    ("ChunkTakeX86_64Partial", "ChunkTakeX86_64Release", "GSPushARM64Chunk", "GSPushRISCV64Tag",
     "GSRpcARM64Phase", "GSRpcRISCV64Held", "IdxDelX86_64Equal", "ScoreRejectedRISCV64Counter",
     "ShuffleARM64Child", "StreamResetRISCV64Nested", "StreamResetRISCV64Trailer",),
    ("ChunkTakeX86_64Equal", "GSPushARM64Attach", "GSPushRISCV64Peer", "GSRpcARM64Restore",
     "GSRpcRISCV64Check", "GSRpcRISCV64Finish", "GSRpcRISCV64Inner", "GSRpcRISCV64Key",
     "GSRpcRISCV64Lengths", "GSRpcRISCV64Outer", "GSRpcRISCV64Reserve", "GSRpcRISCV64Start",
     "MeshRemoveRISCV64Boundary", "ScoreMeshLeaveRISCV64Boundary", "ShuffleARM64Grants",
     "StreamQueueX86_64Memory", "StreamResetRISCV64Call", "StreamResetRISCV64Exit",),
    ("GSPushARM64Equal", "GSPushRISCV64Size", "GSRpcARM64Equal", "GSRpcRISCV64Before",
     "GSRpcRISCV64Emit", "MeshRemoveRISCV64Memory", "MplexEmitX86_64Deterministic",
     "ScoreMeshLeaveRISCV64Memory", "ShuffleARM64Invoke", "StreamResetRISCV64Equal",),
    ("GSPushRISCV64Gates", "GSRpcRISCV64Phase", "GSSendGraftARM64Memory", "MeshRemoveRISCV64Ops",
     "MplexEmitX86_64Invoke", "ScoreMeshLeaveRISCV64Ops", "ShuffleARM64Steps",
     "StreamFreeRISCV64Frame",),
    ("GSPushRISCV64Chunk", "GSPushRISCV64Release", "GSRpcRISCV64Safety", "GSSendGraftARM64Init",
     "MeshRemoveRISCV64Recorded", "MplexEmitX86_64Space", "ScoreMeshLeaveRISCV64Recorded",
     "ShuffleARM64Test", "StreamFreeRISCV64Control", "StreamFreeRISCV64Stack",),
    ("GSPushRISCV64Attach", "GSRpcRISCV64Equal", "GSSendGraftARM64Call", "GSSendGraftARM64Lengths",
     "MeshRemoveRISCV64Frame", "MplexEmitX86_64Applied", "MplexEmitX86_64Receipt",
     "ScoreMeshLeaveARM64Memory", "ScoreMeshLeaveRISCV64Branch", "ScoreMeshLeaveRISCV64Frame",
     "StreamFreeRISCV64Transfer",),
    ("GSPushRISCV64Call", "GSSendGraftARM64Before", "GSSendGraftARM64Reserve",
     "MeshRemoveRISCV64Delta", "MplexEmitX86_64Bridge", "ScoreMeshLeaveARM64Absent",
     "ScoreMeshLeaveARM64Disabled", "ScoreMeshLeaveARM64Empty", "ScoreMeshLeaveARM64Met",
     "ScoreMeshLeaveARM64Outside", "ScoreMeshLeaveARM64Penalty", "ScoreMeshLeaveARM64Young",
     "ScoreMeshLeaveRISCV64Delta", "ScoreMeshLeaveRISCV64Window", "StreamFreeRISCV64Start",),
    ("GSPushRISCV64Safety", "GSSendGraftARM64Read", "MeshRemoveRISCV64Begin",
     "MplexEmitX86_64Storage", "ScoreMeshLeaveARM64Equal", "ScoreMeshLeaveRISCV64CSR",
     "ScoreMeshLeaveRISCV64Retire", "ScoreMeshLeaveRISCV64Transfer", "StreamFreeRISCV64Calls",),
    ("GSPushRISCV64Equal", "GSSendGraftARM64Check", "MeshRemoveRISCV64Entry", "MplexEmitX86_64Spills",
     "ScoreMeshLeaveRISCV64Child", "ScoreMeshLeaveRISCV64Moves",),
    ("GSSendGraftARM64Fill", "GSSendSubRISCV64Frame", "GSSendSubRISCV64Unique",
     "MplexEmitX86_64Invariant", "ScoreMeshLeaveRISCV64Walk",),
    ("GSSendGraftARM64Bytes", "GSSendGraftARM64Trace", "GSSendSubRISCV64Control",
     "GSSendSubRISCV64Delta", "MplexEmitX86_64Carry", "ScoreMeshLeaveRISCV64Stage",),
    ("GSSendGraftARM64Emit", "GSSendGraftARM64Resume", "GSSendSubRISCV64Byte",
     "GSSendSubRISCV64Spills", "GSSendSubRISCV64Transfer", "GossipOutReadyRISCV64Delta",
     "MplexEmitX86_64Observations", "ScoreMeshLeaveRISCV64Absent", "ScoreMeshLeaveRISCV64Arguments",
     "ScoreMeshLeaveRISCV64BadFirst", "ScoreMeshLeaveRISCV64BadSecond",
     "ScoreMeshLeaveRISCV64Compare", "ScoreMeshLeaveRISCV64Disabled", "ScoreMeshLeaveRISCV64Empty",
     "ScoreMeshLeaveRISCV64FirstPass", "ScoreMeshLeaveRISCV64Invalid",
     "ScoreMeshLeaveRISCV64LastPass", "ScoreMeshLeaveRISCV64MinusNo", "ScoreMeshLeaveRISCV64MinusYes",
     "ScoreMeshLeaveRISCV64OppositeNo", "ScoreMeshLeaveRISCV64OppositeYes",
     "ScoreMeshLeaveRISCV64Outside", "ScoreMeshLeaveRISCV64PlusNo", "ScoreMeshLeaveRISCV64PlusYes",
     "ScoreMeshLeaveRISCV64Reload", "ScoreMeshLeaveRISCV64Restore", "ScoreMeshLeaveRISCV64SetUp",
     "ScoreMeshLeaveRISCV64Test", "ScoreMeshLeaveRISCV64WriteBack", "ScoreMeshLeaveRISCV64Young",
     "ScoreMeshLeaveRISCV64Zeros",),
    ("GSSendGraftARM64Targets", "GSSendSubRISCV64Nested", "GSSendSubRISCV64Shifts",
     "MplexEmitX86_64Flags", "ScoreMeshLeaveRISCV64Start",),
    ("GSSendGraftARM64Key", "GSSendSubRISCV64Congruence", "ScoreMeshLeaveRISCV64Safe",
     "ScoreMeshLeaveX86_64Memory",),
    ("GSSendGraftARM64Copy", "GSSendSubRISCV64Held", "ScoreMeshLeaveRISCV64Entry",
     "ScoreMeshLeaveRISCV64Loop", "ScoreMeshLeaveX86_64Absent", "ScoreMeshLeaveX86_64Disabled",
     "ScoreMeshLeaveX86_64Empty", "ScoreMeshLeaveX86_64Met", "ScoreMeshLeaveX86_64Outside",
     "ScoreMeshLeaveX86_64Penalty", "ScoreMeshLeaveX86_64Young",),
    ("GSSendGraftARM64CopyRun", "GSSendSubRISCV64ByteRead", "GSSendSubRISCV64Finish",
     "GSSendSubRISCV64Inner", "GSSendSubRISCV64Outer", "GSSendSubRISCV64Resume",
     "GSSendSubRISCV64Start", "ScoreMeshLeaveRISCV64Decision", "ScoreMeshLeaveRISCV64Storage",
     "ScoreMeshLeaveX86_64Equal",),
    ("GSSendGraftARM64Queue", "GSSendSubRISCV64Check", "GSSendSubRISCV64Emit",
     "GSSendSubRISCV64Lengths", "MeshRemoveX86_64Memory", "ScoreMeshLeaveRISCV64Prepare",),
    ("GSSendGraftARM64Send", "GSSendSubRISCV64Before", "GSSendSubRISCV64Fill", "GSSendSubRISCV64Read",
     "MeshRemoveX86_64Begin", "ScoreMeshLeaveRISCV64Post", "ScoreMeshLeaveRISCV64Select",
     "ScoreMeshLeaveRISCV64Unique",),
    ("GSSendGraftARM64Body", "GSSendSubRISCV64Bound", "GSSendSubRISCV64Write",
     "MeshRemoveX86_64Called", "ScoreMeshLeaveRISCV64Verified",),
    ("GSSendGraftARM64Restore", "GSSendSubRISCV64Copy", "GSSendSubRISCV64Safety",
     "MeshRemoveX86_64Data", "ScoreMeshLeaveRISCV64Equal",),
    ("GSSendGraftARM64Equal", "GSSendSubRISCV64CopyRun", "MeshRemoveRISCV64Called",
     "MeshRemoveX86_64Restore",),
    ("GSSendSubRISCV64Options", "MeshRemoveARM64Memory", "MeshRemoveRISCV64Data",
     "MeshRemoveX86_64Equal",),
    ("GSSendSubRISCV64Queue", "MeshRemoveARM64Begin", "MeshRemoveRISCV64Ready",),
    ("GSSendSubRISCV64Send", "MeshRemoveARM64Called", "MeshRemoveRISCV64Finish",),
    ("GSSendSubRISCV64Body", "MeshRemoveARM64Data", "MeshRemoveRISCV64Equal",),
    ("GSSendSubRISCV64Equal", "MeshRemoveARM64Restore",),
    ("GossipOutReadyRISCV64Frame", "MeshRemoveARM64Equal",),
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
     "Proofs/VarintPutRISCV64Concurrency", "Reference/AppStream", "Reference/BehaviourPenalty",
     "Reference/CheckAddr", "Reference/Copy", "Reference/Decay", "Reference/GsReady",
     "Reference/Hash", "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd",
     "Reference/KeepOutbound", "Reference/McArgs", "Reference/McSent", "Reference/MplexHeader",
     "Reference/MsPut", "Reference/MuxRst", "Reference/PBSize", "Reference/PartialFlags",
     "Reference/PeerOther", "Reference/PeerRelease", "Reference/PeerTopicAt", "Reference/QStreamBind",
     "Reference/RandomBlock", "Reference/RpcSubTypes", "Reference/SeenArgs",
     "Reference/SeenDelivered", "Reference/ShellClock", "Reference/ShellEvent",
     "Reference/ShellLayout", "Reference/StreamAppend", "Reference/StreamIndex", "Reference/TopicAt",
     "Reference/TopicTidy", "Reference/VarintGet", "Requirements/VarintPutX86_64",),
    ("Models/BehaviourPenaltyRISCV64", "Models/Copy", "Models/DecayRISCV64", "Models/HashARM64",
     "Models/HashX86_64", "Models/IdxAddARM64", "Models/McSentX86_64", "Models/MplexHeaderARM64",
     "Models/MsPutX86_64", "Models/MuxRstRISCV64RAM", "Models/PartialFlagsARM64",
     "Models/PeerOtherX86_64", "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64",
     "Models/RandomBlockPack", "Models/SeenDeliveredARM64", "Models/ShellClockX86_64Linux",
     "Models/StreamAppendARM64", "Models/TopicAtARM64", "Models/VarintGet",
     "Proofs/HandleX86_64Steps", "Proofs/MplexHeader", "Proofs/MplexHeaderRISCV64Concurrency",
     "Proofs/TopicTidyRISCV64Decode", "Proofs/VarintGetReference", "Reference/ActionReserve",
     "Reference/ChunkTake", "Reference/GSAlloc", "Reference/GSPush", "Reference/IdxFind",
     "Reference/OnStreamClose", "Reference/Params", "Reference/PbNext", "Reference/PeerEvict",
     "Reference/QStreamOf", "Reference/RandomBelow", "Reference/StreamRemoteFin",
     "Reference/StreamReset", "Reference/TopicFind", "Reference/WantsPartial",
     "Requirements/BehaviourPenaltyARM64", "Requirements/BehaviourPenaltyX86_64",
     "Requirements/HashRISCV64", "Requirements/HeapFree", "Requirements/IdLessRISCV64",),
    ("Models/BehaviourPenaltyRISCV64Scalar", "Models/CopyARM64", "Models/DecayRISCV64Scalar",
     "Models/HashRISCV64Schedule", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxFindARM64", "Models/IdxFindRISCV64Contract",
     "Models/IdxFindX86_64", "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PbNextARM64", "Models/PbNextX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseRISCV64Contract", "Models/PeerReleaseX86_64Contract",
     "Models/RandomBelowARM64", "Models/RandomBlockARM64", "Models/RandomBlockMaterial",
     "Models/SeenDeliveredARM64Contract", "Models/TopicFindARM64", "Models/TopicFindRISCV64Contract",
     "Models/TopicFindX86_64", "Models/WantsPartialARM64", "Proofs/Copy",
     "Proofs/MplexHeaderRISCV64Execution", "Proofs/MplexHeaderX86_64", "Proofs/TopicTidyRISCV64Steps",
     "Proofs/VarintGetLoop", "Reference/FieldBytes", "Reference/IdxDel", "Reference/MplexEmit",
     "Reference/PeerTopic", "Reference/QFin", "Reference/ScoreDelivery", "Reference/ScoreInvalid",
     "Reference/ScoreMeshLeave", "Reference/SeenFind", "Reference/Shuffle", "Reference/StreamFree",
     "Reference/StreamQueue", "Reference/TopicGet", "Requirements/BehaviourPenaltyARM64Equal",
     "Requirements/BehaviourPenaltyX86_64Equal", "Requirements/ChunkTake", "Requirements/GSAlloc",
     "Requirements/GSPush", "Requirements/HashARM64", "Requirements/HashX86_64",
     "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstRISCV64", "Requirements/PbNext",
     "Requirements/QStreamOfRISCV64", "Requirements/StreamRemoteFin", "Requirements/StreamReset",
     "Requirements/TopicAtARM64",),
    ("Models/GSAllocRISCV64", "Models/GSPushRISCV64", "Models/HeapFreeRISCV64",
     "Models/HeapFreeX86_64", "Models/IdxDelX86_64", "Models/IdxFindARM64Contract",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PartialFlagsARM64Contract",
     "Models/PbNextRISCV64", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/PeerTopicARM64", "Models/PeerTopicRISCV64", "Models/PeerTopicX86_64",
     "Models/QFinNotifyRISCV64", "Models/QFinRISCV64", "Models/QStreamOfRISCV64Schedule",
     "Models/RandomBlockARM64Call", "Models/RandomBlockGeometry", "Models/RpcSubRISCV64",
     "Models/ScoreInvalidRISCV64", "Models/ScoreMeshLeaveRISCV64", "Models/ShuffleARM64",
     "Models/StreamFreeRISCV64", "Models/StreamResetRISCV64", "Models/TopicFindARM64Contract",
     "Models/TopicFindRISCV64Schedule", "Models/TopicFindX86_64Contract", "Proofs/CopyARM64Steps",
     "Proofs/MplexHeaderX86_64Concurrency", "Proofs/VarintGetX86_64", "Reference/MeshRemove",
     "Reference/PBVarint", "Requirements/BehaviourPenaltyRISCV64", "Requirements/DecayRISCV64",
     "Requirements/FieldBytes", "Requirements/HashARM64Equal", "Requirements/HashRISCV64Equal",
     "Requirements/HashX86_64Equal", "Requirements/IdxDel", "Requirements/KeepOutboundRISCV64Access",
     "Requirements/MplexEmit", "Requirements/MplexHeaderRISCV64Equal",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/PeerTopic", "Requirements/QFinNotify", "Requirements/ScoreDelivery",
     "Requirements/ScoreInvalid", "Requirements/ScoreMeshLeave", "Requirements/StreamFree",
     "Requirements/StreamQueue", "Requirements/TopicAtARM64Equal",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/MeshRemoveRISCV64", "Models/PbNextARM64Contract",
     "Models/PbNextX86_64Contract", "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/RandomBlockARM64Entry", "Models/RandomBlockBounds", "Models/TopicGetScanX86_64",
     "Proofs/VarintGetX86_64Replay", "Reference/CtlPrune", "Reference/PBHead", "Reference/RpcSub",
     "Requirements/BehaviourPenaltyRISCV64Execution", "Requirements/DecayRISCV64Equal",
     "Requirements/IdxFindARM64Equal", "Requirements/IdxFindX86_64Equal", "Requirements/MeshRemove",
     "Requirements/MplexEmitPrefix", "Requirements/MplexHeaderX86_64Equal",
     "Requirements/MsPutRISCV64Equal", "Requirements/OnStreamCloseARM64Equal",
     "Requirements/OnStreamCloseRISCV64Equal", "Requirements/OnStreamCloseX86_64Equal",
     "Requirements/PartialFlagsARM64Equal", "Requirements/QFin", "Requirements/TopicFindARM64Equal",
     "Requirements/TopicFindRISCV64Equal", "Requirements/TopicFindX86_64Equal",),
    ("Models/ChunkTakeX86_64", "Models/GSAllocARM64", "Models/GSAllocX86_64", "Models/GSPushARM64",
     "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/MeshRemoveARM64",
     "Models/MeshRemoveX86_64", "Models/PbNextRISCV64Contract", "Models/RandomBelowGeometry",
     "Models/RandomBlockARM64Trace", "Models/RpcSubARM64", "Models/RpcSubX86_64",
     "Models/ScoreDeliveryARM64", "Models/ScoreDeliveryX86_64", "Models/ScoreMeshLeaveARM64",
     "Models/ScoreMeshLeaveX86_64", "Models/StreamQueueX86_64", "Models/StreamResetARM64",
     "Models/StreamResetX86_64", "Models/TopicGetScanX86_64Contract", "Proofs/MplexHeaderX86_64Equal",
     "Proofs/VarintGetX86_64Terminal", "Reference/GSRpc", "Reference/PBBytes",
     "Requirements/BehaviourPenaltyRISCV64Equal", "Requirements/CtlPrune",
     "Requirements/HeapFreeX86_64Equal", "Requirements/MplexEmitMemory",
     "Requirements/PbNextARM64Equal", "Requirements/PbNextX86_64Equal",
     "Requirements/PeerEvictARM64Equal", "Requirements/RpcSub", "Requirements/WantsPartialARM64",),
    ("Models/ChunkTakeX86_64Contract", "Models/GSAllocRISCV64Contract", "Models/GSPushARM64Contract",
     "Models/GSPushRISCV64Contract", "Models/GSRpcARM64", "Models/GSRpcRISCV64",
     "Models/PBBytesX86_64", "Models/PeerTopicRISCV64Contract", "Models/QFinNotifyRISCV64Contract",
     "Models/RandomBelowBounds", "Models/RpcSubARM64Contract", "Models/RpcSubCursor",
     "Models/RpcSubDeparture", "Models/ScoreInvalidRISCV64Contract", "Models/ShuffleGeometry",
     "Models/StreamResetARM64Contract", "Models/StreamResetRISCV64Contract",
     "Models/StreamResetX86_64Contract", "Proofs/VarintGetX86_64Payload", "Reference/GSSendExt",
     "Reference/GSSendGraft", "Reference/GSSendSub", "Requirements/GSRpc",
     "Requirements/HeapFreeARM64Equal", "Requirements/HeapFreeRISCV64Equal",
     "Requirements/MplexEmitCalls", "Requirements/PBBytes", "Requirements/PbNextRISCV64Equal",
     "Requirements/RandomBlockARM64Equal", "Requirements/StreamAppendARM64",),
    ("Models/GSAllocARM64Contract", "Models/GSAllocX86_64Contract", "Models/GSRpcRISCV64Contract",
     "Models/GSSendExtRISCV64", "Models/GSSendGraftARM64", "Models/GSSendSubRISCV64",
     "Models/IdxDelX86_64Contract", "Models/PBBytesX86_64Contract", "Models/PeerTopicARM64Contract",
     "Models/PeerTopicX86_64Contract", "Models/QFinRISCV64Contract", "Models/RandomBelowARM64Trace",
     "Models/RpcSubX86_64Contract", "Models/ScoreDeliveryARM64Contract",
     "Models/ScoreDeliveryX86_64Contract", "Models/ScoreMeshLeaveARM64Contract",
     "Models/ScoreMeshLeaveX86_64Contract", "Reference/GossipOutReady",
     "Requirements/ChunkTakeX86_64Equal", "Requirements/GSAllocRISCV64Equal",
     "Requirements/GSPushARM64Equal", "Requirements/GSPushRISCV64Equal", "Requirements/GSSendExt",
     "Requirements/GSSendGraft", "Requirements/GSSendSub", "Requirements/MplexEmitReceipts",
     "Requirements/PeerTopicRISCV64Equal", "Requirements/ScoreInvalidRISCV64Equal",
     "Requirements/StreamResetRISCV64Equal",),
    ("Models/GSRpcARM64Contract", "Models/GSSendExtRISCV64Contract",
     "Models/GSSendSubRISCV64Contract", "Models/GossipOutReadyRISCV64", "Models/IdxDelX86_64Schedule",
     "Models/MplexEmitX86_64", "Models/RandomBelowARM64Entry", "Models/ScoreMeshLeaveRISCV64Contract",
     "Models/StreamFreeRISCV64Contract", "Requirements/GSAllocARM64Equal",
     "Requirements/GSAllocX86_64Equal", "Requirements/GSRpcRISCV64Equal",
     "Requirements/GossipOutReady", "Requirements/MplexEmitBoundary",
     "Requirements/PBBytesX86_64Equal", "Requirements/PeerTopicARM64Equal",
     "Requirements/PeerTopicX86_64Equal", "Requirements/ScoreMeshLeaveARM64Equal",
     "Requirements/ScoreMeshLeaveX86_64Equal",),
    ("Models/GSSendGraftARM64Contract", "Models/MeshRemoveARM64Contract",
     "Models/MeshRemoveX86_64Contract", "Models/MplexEmitX86_64Segments",
     "Models/StreamQueueX86_64Contract", "Requirements/GSRpcARM64Equal",
     "Requirements/GSSendExtRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",
     "Requirements/IdxDelX86_64Equal", "Requirements/RandomBelowARM64Equal",
     "Requirements/ScoreMeshLeaveRISCV64Equal", "Requirements/StreamFreeRISCV64Equal",),
    ("Models/GSSendGraftARM64Run", "Models/GossipOutReadyRISCV64Contract",
     "Models/MeshRemoveRISCV64Contract", "Models/MplexEmitX86_64Trace", "Models/ShuffleARM64Trace",
     "Models/StreamQueueX86_64Schedule", "Requirements/MeshRemoveARM64Equal",
     "Requirements/MeshRemoveX86_64Equal",),
    ("Models/MplexEmitX86_64Memory", "Models/RpcSubARM64Entry", "Models/RpcSubX86_64Entry",
     "Models/ShuffleARM64Entry", "Requirements/GSSendGraftARM64Equal",
     "Requirements/MeshRemoveRISCV64Equal", "Requirements/StreamQueueX86_64Equal",),
    ("Models/MplexEmitX86_64Calls", "Models/RpcSubARM64Events", "Models/RpcSubARM64Sites",
     "Models/RpcSubRISCV64Entry", "Models/RpcSubX86_64Events", "Models/RpcSubX86_64Sites",
     "Models/ShuffleARM64Call", "Requirements/RpcSubARM64Closing", "Requirements/RpcSubX86_64Closing",),
    ("Models/MplexEmitX86_64Space", "Models/RpcSubARM64Decoder", "Models/RpcSubARM64Digest",
     "Models/RpcSubARM64Find", "Models/RpcSubARM64Leave", "Models/RpcSubARM64Notify",
     "Models/RpcSubARM64Updates", "Models/RpcSubRISCV64Events", "Models/RpcSubRISCV64Sites",
     "Models/RpcSubX86_64Decoder", "Models/RpcSubX86_64Digest", "Models/RpcSubX86_64Find",
     "Models/RpcSubX86_64Leave", "Models/RpcSubX86_64Notify", "Models/RpcSubX86_64Updates",
     "Requirements/RpcSubRISCV64Closing",),
    ("Models/MplexEmitX86_64Loan", "Models/RpcSubARM64Announce", "Models/RpcSubARM64Choice",
     "Models/RpcSubARM64Comparison", "Models/RpcSubARM64Creation", "Models/RpcSubARM64GatePath",
     "Models/RpcSubARM64Loop", "Models/RpcSubARM64Pack", "Models/RpcSubARM64Retire",
     "Models/RpcSubRISCV64Decoder", "Models/RpcSubRISCV64Digest", "Models/RpcSubRISCV64Find",
     "Models/RpcSubRISCV64Leave", "Models/RpcSubRISCV64Notify", "Models/RpcSubRISCV64Updates",
     "Models/RpcSubX86_64Announce", "Models/RpcSubX86_64Choice", "Models/RpcSubX86_64Comparison",
     "Models/RpcSubX86_64Creation", "Models/RpcSubX86_64GatePath", "Models/RpcSubX86_64Loop",
     "Models/RpcSubX86_64Pack", "Models/RpcSubX86_64Retire",),
    ("Models/MplexEmitX86_64Contract", "Models/RpcSubARM64Search", "Models/RpcSubRISCV64Announce",
     "Models/RpcSubRISCV64Choice", "Models/RpcSubRISCV64Comparison", "Models/RpcSubRISCV64Creation",
     "Models/RpcSubRISCV64GatePath", "Models/RpcSubRISCV64Loop", "Models/RpcSubRISCV64Pack",
     "Models/RpcSubRISCV64Retire", "Models/RpcSubX86_64Search",),
    ("Models/RpcSubRISCV64Search", "Requirements/RpcSubARM64Execution",
     "Requirements/RpcSubX86_64Execution",),
    ("Requirements/RpcSubARM64Pairs", "Requirements/RpcSubRISCV64Execution",
     "Requirements/RpcSubX86_64Pairs",),
    ("Requirements/RpcSubARM64Equal", "Requirements/RpcSubRISCV64Pairs",
     "Requirements/RpcSubX86_64Equal",),
    ("Requirements/RpcSubRISCV64Equal",),
)
SUBMISSION = (
    ("RpcSubARM64Scalar", "RpcSubGeometry", "RpcSubRISCV64Decoder", "RpcSubX86_64Effects",),
    ("RpcSubARM64StepsPart0", "RpcSubARM64StepsPart1", "RpcSubARM64StepsPart2",
     "RpcSubARM64StepsPart3", "RpcSubARM64StepsPart4", "RpcSubARM64StepsPart5",
     "RpcSubARM64StepsPart6", "RpcSubBuffers", "RpcSubRISCV64Decode0", "RpcSubRISCV64Decode1",
     "RpcSubRISCV64Decode2", "RpcSubRISCV64Decode3", "RpcSubRISCV64Decode4", "RpcSubRISCV64Decode5",
     "RpcSubRISCV64Decode6", "RpcSubScan", "RpcSubX86_64Scalar",),
    ("RpcSubARM64Steps", "RpcSubAddress", "RpcSubBytes", "RpcSubRISCV64Steps",
     "RpcSubX86_64StepsPart0", "RpcSubX86_64StepsPart1", "RpcSubX86_64StepsPart2",
     "RpcSubX86_64StepsPart3", "RpcSubX86_64StepsPart4", "RpcSubX86_64StepsPart5",
     "RpcSubX86_64StepsPart6",),
    ("RpcSubARM64SegmentsPart0", "RpcSubARM64SegmentsPart1", "RpcSubARM64SegmentsPart2",
     "RpcSubARM64SegmentsPart3", "RpcSubARM64SegmentsPart4", "RpcSubARM64SegmentsPart5",
     "RpcSubARM64SegmentsPart6", "RpcSubLocal", "RpcSubRISCV64Fetch", "RpcSubX86_64Steps",),
    ("RpcSubARM64Segments", "RpcSubData", "RpcSubMove", "RpcSubRISCV64Boundary",
     "RpcSubX86_64Segments",),
    ("RpcSubARM64View", "RpcSubKey", "RpcSubRISCV64Memory", "RpcSubX86_64View",),
    ("RpcSubARM64Begin", "RpcSubFree", "RpcSubPayload", "RpcSubRISCV64Ops", "RpcSubX86_64Begin",),
    ("RpcSubARM64Facts", "RpcSubNotification", "RpcSubRISCV64Recorded", "RpcSubRISCV64View",
     "RpcSubX86_64Enter",),
    ("RpcSubARM64Enter", "RpcSubAppend", "RpcSubRISCV64Branch", "RpcSubX86_64Restore",
     "RpcSubX86_64Scratch",),
    ("RpcSubARM64Restore", "RpcSubARM64Scratch", "RpcSubRISCV64Flow", "RpcSubRow",
     "RpcSubX86_64Branch0", "RpcSubX86_64Branch1", "RpcSubX86_64Branch2", "RpcSubX86_64Branch3",
     "RpcSubX86_64Branch4", "RpcSubX86_64Branch5", "RpcSubX86_64Branch6", "RpcSubX86_64Branch7",
     "RpcSubX86_64Byte", "RpcSubX86_64Capture", "RpcSubX86_64Commit", "RpcSubX86_64Delivery",
     "RpcSubX86_64Detach", "RpcSubX86_64Gate", "RpcSubX86_64Read", "RpcSubX86_64Search",
     "RpcSubX86_64Setup", "RpcSubX86_64Shield", "RpcSubX86_64Stage", "RpcSubX86_64Tick",
     "RpcSubX86_64Tidy",),
    ("RpcSubARM64Branch0", "RpcSubARM64Branch1", "RpcSubARM64Branch2", "RpcSubARM64Branch3",
     "RpcSubARM64Branch4", "RpcSubARM64Branch5", "RpcSubARM64Branch6", "RpcSubARM64Branch7",
     "RpcSubARM64Byte", "RpcSubARM64Capture", "RpcSubARM64Commit", "RpcSubARM64Delivery",
     "RpcSubARM64Detach", "RpcSubARM64Gate", "RpcSubARM64Read", "RpcSubARM64Search",
     "RpcSubARM64Setup", "RpcSubARM64Shield", "RpcSubARM64Stage", "RpcSubARM64Tick",
     "RpcSubARM64Tidy", "RpcSubDeparture", "RpcSubRISCV64Begin", "RpcSubRISCV64Jump",
     "RpcSubX86_64Choice", "RpcSubX86_64Invoke0", "RpcSubX86_64Invoke1", "RpcSubX86_64Invoke2",
     "RpcSubX86_64Transfer",),
    ("RpcSubARM64Choice", "RpcSubARM64Invoke0", "RpcSubARM64Invoke1", "RpcSubARM64Invoke2",
     "RpcSubARM64Transfer", "RpcSubPreserve", "RpcSubRISCV64Enter", "RpcSubX86_64Copy",
     "RpcSubX86_64DecodeField", "RpcSubX86_64Digest", "RpcSubX86_64Find", "RpcSubX86_64Removal",),
    ("RpcSubARM64Copy", "RpcSubARM64DecodeField", "RpcSubARM64Digest", "RpcSubARM64Find",
     "RpcSubARM64Removal", "RpcSubRISCV64Restore", "RpcSubRISCV64Scratch", "RpcSubX86_64Leave",
     "RpcSubX86_64Prepare",),
    ("RpcSubARM64Leave", "RpcSubARM64Prepare", "RpcSubRISCV64Branch0", "RpcSubRISCV64Branch1",
     "RpcSubRISCV64Branch2", "RpcSubRISCV64Branch3", "RpcSubRISCV64Branch4", "RpcSubRISCV64Branch5",
     "RpcSubRISCV64Branch6", "RpcSubRISCV64Branch7", "RpcSubRISCV64Byte", "RpcSubRISCV64Capture",
     "RpcSubRISCV64Commit", "RpcSubRISCV64Delivery", "RpcSubRISCV64Detach", "RpcSubRISCV64Gate",
     "RpcSubRISCV64Read", "RpcSubRISCV64Search", "RpcSubRISCV64Setup", "RpcSubRISCV64Shield",
     "RpcSubRISCV64Stage", "RpcSubRISCV64Tick", "RpcSubRISCV64Tidy", "RpcSubX86_64Collect",
     "RpcSubX86_64Pack",),
    ("RpcSubARM64Collect", "RpcSubARM64Pack", "RpcSubRISCV64Choice", "RpcSubRISCV64Invoke0",
     "RpcSubRISCV64Invoke1", "RpcSubRISCV64Invoke2", "RpcSubRISCV64Transfer", "RpcSubX86_64Clear",
     "RpcSubX86_64Decode", "RpcSubX86_64Lookup", "RpcSubX86_64Start",),
    ("RpcSubARM64Clear", "RpcSubARM64Decode", "RpcSubARM64Lookup", "RpcSubARM64Start",
     "RpcSubRISCV64Copy", "RpcSubRISCV64DecodeField", "RpcSubRISCV64Digest", "RpcSubRISCV64Find",
     "RpcSubRISCV64Removal", "RpcSubX86_64Compare",),
    ("RpcSubARM64Compare", "RpcSubRISCV64Leave", "RpcSubRISCV64Prepare", "RpcSubX86_64Notify",),
    ("RpcSubARM64Notify", "RpcSubRISCV64Collect", "RpcSubRISCV64Pack", "RpcSubX86_64Announce",),
    ("RpcSubARM64Announce", "RpcSubRISCV64Clear", "RpcSubRISCV64Decode", "RpcSubRISCV64Lookup",
     "RpcSubRISCV64Start", "RpcSubX86_64Join",),
    ("RpcSubARM64Join", "RpcSubRISCV64Compare", "RpcSubX86_64Retire",),
    ("RpcSubARM64Retire", "RpcSubRISCV64Notify", "RpcSubX86_64Quit",),
    ("RpcSubARM64Quit", "RpcSubRISCV64Announce", "RpcSubX86_64Ending",),
    ("RpcSubARM64Ending", "RpcSubRISCV64Join", "RpcSubX86_64Actions",),
    ("RpcSubARM64Actions", "RpcSubRISCV64Retire", "RpcSubX86_64Complete",),
    ("RpcSubARM64Complete", "RpcSubRISCV64Quit", "RpcSubX86_64Unique",),
    ("RpcSubARM64Unique", "RpcSubRISCV64Ending", "RpcSubX86_64Pairs",),
    ("RpcSubARM64Pairs", "RpcSubRISCV64Actions", "RpcSubX86_64Cost",),
    ("RpcSubARM64Cost", "RpcSubRISCV64Complete", "RpcSubX86_64Bounds",),
    ("RpcSubARM64Bounds", "RpcSubRISCV64Unique", "RpcSubX86_64Equal",),
    ("RpcSubARM64Equal", "RpcSubRISCV64Pairs",),
    ("RpcSubRISCV64Cost",),
    ("RpcSubRISCV64Bounds",),
    ("RpcSubRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.RpcSub" then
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
    if len(prior) != 12515:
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
        filename = f"RpcSub{isa}Equal"
        prefix = f"Libp2p.RpcSub.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="rpc-sub-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
