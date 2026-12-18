#!/usr/bin/env python3
"""Check the Yamux frame emission Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/yamux-emit")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "e1c08a0d3be7cef7603a74f8e03cdb819394e1fd"
PRIOR_CANDIDATE = "8615c2e4f99594133d6f756f96ef0cfd45887e95"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("AllocSlotReference", "BehaviourPenaltyRISCV64Decode", "ChunkTakeARM64Steps",
     "ChunkTakeRISCV64Decode", "GSAllocRISCV64Decode", "GSAllocReference", "GSPushFields",
     "GSPushRISCV64Decode", "GSRpcRISCV64Decode", "GSSendSubRISCV64Decode",
     "GossipOutReadyRISCV64Decode", "HeapFreeARM64Steps", "HeapFreeMetadata", "HeapFreeRISCV64Decode",
     "HeapFreeRISCV64Unique", "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps",
     "IdxAddReduction", "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings",
     "IdxFindReference", "IdxFindX86_64Steps", "KeepOutboundRISCV64Decode",
     "ListOutboundRISCV64Decode", "MsPutRISCV64Decode", "MsPutRISCV64Interleavings", "MsPutReference",
     "MsPutX86_64Steps", "MuxRstRISCV64Decode", "OnStreamCloseRISCV64Decode",
     "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference", "OnStreamCloseX86_64Steps",
     "PeerConnsRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerOtherX86_64Steps", "PeerReleaseReference", "QEventRISCV64Decode",
     "QEventRISCV64Interleavings", "QFinRISCV64Decode", "QStreamOfRISCV64Decode",
     "QStreamOfRISCV64Interleavings", "RISCV64FFlags", "ShellLayoutReference",
     "StreamResetARM64Steps", "StreamResetRISCV64Decode",),
    ("BehaviourPenaltyRISCV64Fetch", "ChunkTakeARM64Segments", "ChunkTakeRISCV64Fetch",
     "ChunkTakeRISCV64Unique", "ChunkTakeX86_64Effects", "GSAllocRISCV64Fetch",
     "GSAllocRISCV64Unique", "GSAllocX86_64Effects", "GSPushRISCV64Fetch", "GSPushRISCV64Unique",
     "GSRpcRISCV64Fetch", "GSSendSubRISCV64Fetch", "GossipOutReadyRISCV64Fetch",
     "HeapFreeARM64Segments", "HeapFreeFields", "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch",
     "IdxAddARM64Frame", "IdxDelReference", "IdxDelX86_64Effects", "IdxFindBounds",
     "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "McSentX86_64Steps", "MsPutRISCV64Fetch",
     "MsPutRISCV64Steps", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch",
     "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps",
     "PeerEvictARM64Segments", "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QFinRISCV64Fetch",
     "QStreamOfRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",
     "StreamQueueX86_64Effects", "StreamResetARM64Segments", "StreamResetRISCV64Fetch",
     "StreamResetRISCV64Unique",),
    ("AllocSlotARM64Steps", "BehaviourPenaltyRISCV64Retire", "ChunkTakeX86_64Steps",
     "GSAllocX86_64Part0", "GSAllocX86_64Part1", "GSAllocX86_64Part2", "HeapFreeWords",
     "HeapFreeX86_64Effect", "IdLessRISCV64Boundary", "IdxDelBounds", "IdxDelX86_64Part0",
     "IdxDelX86_64Part1", "IdxDelX86_64Part2", "IdxFindAccess", "IdxFindRISCV64RAM",
     "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "ListOutboundRISCV64Steps", "MsPutRISCV64RAM",
     "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps",
     "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready", "PeerConnsRISCV64RAM",
     "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "StreamQueueX86_64Steps",),
    ("AllocSlotARM64Frame", "ChunkTakeRISCV64Boundary", "ChunkTakeX86_64Segments",
     "GSAllocRISCV64Boundary", "GSAllocWords", "GSAllocX86_64Steps", "GSPushRISCV64Boundary",
     "GSRpcRISCV64Boundary", "GSSendSubRISCV64Boundary", "GossipOutReadyRISCV64Boundary",
     "HeapFreeRISCV64Boundary", "HeapFreeX86_64Steps0", "HeapFreeX86_64Steps1",
     "HeapFreeX86_64Steps2", "IdLessRISCV64Support", "IdxDelX86_64Length", "IdxDelX86_64Steps",
     "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "MsPutRISCV64Boundary",
     "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame",
     "PeerReleaseARM64Schedule", "QEventRISCV64Support", "QFinRISCV64Boundary",
     "QStreamOfRISCV64Support", "SeenFindTransport", "StreamQueueX86_64Segments", "StreamResetFields",
     "StreamResetRISCV64Boundary",),
    ("AllocSlotARM64Memory", "ChunkTakeFields", "GSAllocRISCV64Safe", "GSAllocX86_64Segments",
     "GSRpcWords", "HeapFreeX86_64Steps", "IdxDelX86_64Segments", "IdxFindRISCV64Locality",
     "IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary", "MsPutRISCV64Locality",
     "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop",
     "StreamQueueReference", "StreamResetView",),
    ("AllocSlotARM64Clear", "GSRpcEdits", "GSRpcLimits", "HeapFreeX86_64Segments",
     "IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "MsPutRISCV64Path",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "StreamResetTrailer",),
    ("GSSendExtWords", "GSSendSubWords", "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar",
     "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsPutRISCV64Observations",
     "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar",
     "PeerReleaseARM64Equal",),
    ("GSSendSubSpan", "GossipOutReadyReference", "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access",
     "MsPutRISCV64Branches", "MsPutRISCV64Ops", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory",
     "PeerEvictX86_64Memory",),
    ("ChunkTakeRISCV64Memory", "GSAllocRISCV64Memory", "GSPushRISCV64Memory", "GSRpcRISCV64Memory",
     "GSSendSubRISCV64Memory", "GossipOutReadyRISCV64Memory", "HeapFreeARM64Memory",
     "HeapFreeRISCV64Memory", "IdxDelX86_64Memory", "KeepOutboundRISCV64Memory", "MsPutRISCV64Store",
     "OnStreamCloseRISCV64Return", "PeerEvictX86_64Setup", "QFinRISCV64Ops",
     "StreamResetRISCV64Memory",),
    ("ChunkTakeRISCV64Ops", "GSAllocRISCV64Ops", "GSAllocX86_64Memory", "GSPushRISCV64Ops",
     "GSRpcRISCV64Ops", "GSSendSubRISCV64Ops", "GossipOutReadyRISCV64Ops", "HeapFreeARM64ABI",
     "HeapFreeARM64Entry", "HeapFreeARM64Flags", "HeapFreeARM64Probe", "HeapFreeARM64Top",
     "HeapFreeRISCV64Ops", "HeapFreeX86_64Memory", "IdxDelX86_64Frame",
     "KeepOutboundRISCV64BranchOps", "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops",
     "StreamResetRISCV64Ops",),
    ("ChunkTakeRISCV64Recorded", "GSAllocRISCV64Recorded", "GSAllocX86_64Back", "GSAllocX86_64Safe",
     "GSPushRISCV64Recorded", "GSRpcRISCV64Recorded", "GSSendSubRISCV64Recorded",
     "GossipOutReadyRISCV64Recorded", "HeapFreeARM64Detach00", "HeapFreeARM64Detach01",
     "HeapFreeARM64Detach10", "HeapFreeARM64Detach11", "HeapFreeARM64Insert0", "HeapFreeARM64Insert1",
     "HeapFreeARM64Setup", "HeapFreeRISCV64Recorded", "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1",
     "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1", "HeapFreeX86_64Leave", "HeapFreeX86_64Parts",
     "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1", "HeapFreeX86_64Setup", "HeapFreeX86_64Top0",
     "HeapFreeX86_64Top1", "IdxDelX86_64Init", "IdxDelX86_64Rounds", "MsPutRISCV64Loop",
     "StreamResetRISCV64Recorded",),
    ("GSAllocRISCV64Branch", "GSAllocX86_64Advance", "GSAllocX86_64Exhausted", "GSAllocX86_64Finish",
     "GSAllocX86_64Grow", "GSAllocX86_64Init", "GSAllocX86_64Ready", "GSAllocX86_64Split",
     "GSAllocX86_64Start", "GSAllocX86_64Take", "GSAllocX86_64TakeNext", "GSAllocX86_64Toolarge",
     "HeapFreeARM64Walk", "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar", "HeapFreeX86_64Detach00",
     "HeapFreeX86_64Detach01", "HeapFreeX86_64Detach10", "HeapFreeX86_64Detach11",
     "HeapFreeX86_64Promote", "IdxDelX86_64Bytes", "MsPutRISCV64Setup", "StreamResetRISCV64Branch",),
    ("GSAllocX86_64Equal", "HeapFreeARM64Equal", "HeapFreeRISCV64Loop", "HeapFreeX86_64Walk",
     "IdxDelX86_64Hash", "MsPutRISCV64Call",),
    ("ChunkTakeARM64Memory", "HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1",
     "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00",
     "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11",
     "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0",
     "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0",
     "HeapFreeRISCV64Top1", "HeapFreeX86_64Equal", "IdxDelX86_64Start", "MsPutRISCV64Equal",
     "StreamResetARM64Memory",),
    ("ChunkTakeARM64Setup", "ChunkTakeX86_64Memory", "GSAllocRISCV64Ready", "HeapFreeRISCV64Walk",
     "IdxDelX86_64Probe", "StreamResetARM64Setup",),
    ("ChunkTakeARM64Call", "ChunkTakeX86_64Setup", "GSAllocRISCV64Control", "HeapFreeRISCV64Finish",
     "IdxDelX86_64Occupied",),
    ("ChunkTakeARM64Restore", "ChunkTakeX86_64Call", "GSAllocRISCV64Frame", "HeapFreeRISCV64Safety",
     "IdxDelX86_64Finish", "IdxDelX86_64Jumps",),
    ("ChunkTakeARM64Held", "ChunkTakeX86_64Restore", "GSAllocRISCV64Advance",
     "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow", "GSAllocRISCV64Init",
     "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split", "GSAllocRISCV64Start",
     "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "HeapFreeRISCV64Equal", "IdxDelX86_64Advance",),
    ("ChunkTakeARM64Start", "ChunkTakeRISCV64Frame", "ChunkTakeX86_64Held", "GSAllocRISCV64Equal",
     "GSPushRISCV64Frame", "IdxDelX86_64Move", "StreamResetRISCV64Frame",),
    ("ChunkTakeARM64Copy", "ChunkTakeRISCV64Control", "ChunkTakeRISCV64Delta",
     "ChunkTakeRISCV64Finish", "ChunkTakeRISCV64Transfer", "ChunkTakeX86_64Start",
     "GSPushRISCV64Finish", "GSPushRISCV64Transfer", "GSRpcRISCV64Frame", "GSRpcRISCV64Unique",
     "IdxDelX86_64Sides", "StreamResetRISCV64Setup",),
    ("ChunkTakeARM64Loop", "ChunkTakeRISCV64Byte", "ChunkTakeRISCV64State", "ChunkTakeX86_64Copy",
     "GSPushRISCV64Nested", "GSRpcRISCV64Control", "GSRpcRISCV64Delta", "GSRpcRISCV64Transfer",
     "IdxDelX86_64Choose", "StreamResetRISCV64Transfer",),
    ("ChunkTakeARM64Book", "ChunkTakeRISCV64Held", "ChunkTakeRISCV64Nested", "ChunkTakeX86_64Loop",
     "GSPushRISCV64Control", "GSRpcRISCV64Byte", "GSRpcRISCV64Spills", "IdxDelX86_64Traverse",
     "StreamResetRISCV64Test",),
    ("ChunkTakeARM64Partial", "ChunkTakeARM64Release", "ChunkTakeRISCV64Book", "ChunkTakeRISCV64One",
     "ChunkTakeRISCV64Resume", "ChunkTakeRISCV64Start", "ChunkTakeX86_64Book", "GSPushRISCV64Read",
     "GSRpcRISCV64Nested", "GSRpcRISCV64Read", "GSRpcRISCV64Shifts", "IdxDelX86_64Verify",
     "StreamResetRISCV64Enter", "StreamResetRISCV64Finish",),
    ("ChunkTakeARM64Equal", "ChunkTakeRISCV64Release", "ChunkTakeRISCV64Safety",
     "ChunkTakeRISCV64Setup", "ChunkTakeX86_64Partial", "ChunkTakeX86_64Release", "GSPushRISCV64Tag",
     "GSRpcRISCV64Held", "IdxDelX86_64Equal", "StreamResetRISCV64Nested", "StreamResetRISCV64Trailer",),
    ("ChunkTakeRISCV64Loop", "ChunkTakeX86_64Equal", "GSPushRISCV64Peer", "GSRpcRISCV64Check",
     "GSRpcRISCV64Finish", "GSRpcRISCV64Inner", "GSRpcRISCV64Key", "GSRpcRISCV64Lengths",
     "GSRpcRISCV64Outer", "GSRpcRISCV64Reserve", "GSRpcRISCV64Start", "StreamQueueX86_64Memory",
     "StreamResetRISCV64Call", "StreamResetRISCV64Exit",),
    ("ChunkTakeRISCV64Call", "GSPushRISCV64Size", "GSRpcRISCV64Before", "GSRpcRISCV64Emit",
     "StreamResetRISCV64Equal",),
    ("ChunkTakeRISCV64Equal", "GSPushRISCV64Gates", "GSRpcRISCV64Phase",),
    ("GSPushRISCV64Chunk", "GSPushRISCV64Release", "GSRpcRISCV64Safety",),
    ("GSPushRISCV64Attach", "GSRpcRISCV64Equal",),
    ("GSPushRISCV64Call",),
    ("GSPushRISCV64Safety",),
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
)
EXPECTED = (
    ("Models/HandleX86_64", "Models/IdxFindRISCV64", "Models/MplexHeaderX86_64",
     "Models/MsPutRISCV64", "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64",
     "Models/PeerConnsRISCV64", "Models/PeerReleaseRISCV64", "Models/QStreamOfRISCV64",
     "Models/RISCV64FFlags", "Models/TopicTidyRISCV64", "Models/VarintGetX86_64",
     "Models/VarintPutARM64", "Models/YamuxHeaderARM64", "Models/YamuxHeaderRISCV64Call",
     "Proofs/YamuxHeaderRISCV64Decode", "Proofs/YamuxHeaderRISCV64Steps",
     "Proofs/YamuxHeaderX86_64Steps", "Reference/AllocSlot", "Reference/AppStream",
     "Reference/GsReady", "Reference/Hash", "Reference/HeapFree", "Reference/IdLess",
     "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs", "Reference/McSent",
     "Reference/MplexHeader", "Reference/MsPut", "Reference/MuxRst", "Reference/PBSize",
     "Reference/PeerOther", "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs",
     "Reference/ShellEvent", "Reference/ShellLayout", "Reference/TopicTidy", "Reference/VarintGet",
     "Reference/YamuxBytes", "Requirements/YamuxHeaderX86_64Equal",),
    ("Models/AllocSlotARM64", "Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64",
     "Models/McSentX86_64", "Models/MplexHeaderARM64", "Models/MsPutX86_64",
     "Models/MuxRstRISCV64RAM", "Models/PeerOtherX86_64", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/VarintGet", "Models/YamuxHeaderARM64Trace",
     "Models/YamuxHeaderRISCV64Trace", "Proofs/HandleX86_64Steps", "Proofs/TopicTidyRISCV64Decode",
     "Proofs/VarintGetReference", "Proofs/YamuxBytes", "Proofs/YamuxHeaderARM64",
     "Proofs/YamuxHeaderRISCV64Fetch", "Proofs/YamuxHeaderX86_64Invocation", "Reference/ChunkTake",
     "Reference/GSAlloc", "Reference/GSPush", "Reference/IdxFind", "Reference/OnStreamClose",
     "Reference/PeerEvict", "Reference/QStreamOf", "Reference/StreamRemoteFin",
     "Reference/StreamReset", "Reference/TopicFind", "Requirements/HeapFree",
     "Requirements/IdLessRISCV64",),
    ("Models/AllocSlotARM64Contract", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64",
     "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/TopicFindX86_64", "Proofs/TopicTidyRISCV64Steps",
     "Proofs/VarintGetLoop", "Proofs/YamuxHeaderRISCV64RAM", "Proofs/YamuxHeaderReference",
     "Reference/IdxDel", "Reference/QFin", "Reference/SeenFind", "Reference/StreamQueue",
     "Reference/YamuxEmit", "Requirements/ChunkTake", "Requirements/GSAlloc", "Requirements/GSPush",
     "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstRISCV64",
     "Requirements/QStreamOfRISCV64", "Requirements/StreamRemoteFin", "Requirements/StreamReset",
     "Requirements/YamuxHeaderARM64Equal", "Requirements/YamuxHeaderRISCV64Equal",),
    ("Models/ChunkTakeRISCV64", "Models/GSAllocRISCV64", "Models/GSPushRISCV64",
     "Models/HeapFreeRISCV64", "Models/HeapFreeX86_64", "Models/IdxDelX86_64",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64", "Models/QFinRISCV64",
     "Models/QStreamOfRISCV64Schedule", "Models/StreamResetRISCV64", "Models/TopicFindX86_64Contract",
     "Proofs/VarintGetX86_64", "Proofs/YamuxHeaderARM64Reference",
     "Proofs/YamuxHeaderRISCV64Boundary", "Proofs/YamuxHeaderRISCV64Reference",
     "Proofs/YamuxHeaderX86_64Bytes", "Reference/PBVarint", "Requirements/AllocSlotARM64Equal",
     "Requirements/IdxDel", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal", "Requirements/QFinNotify", "Requirements/StreamQueue",
     "Requirements/YamuxEmit",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Models/TopicGetScanX86_64", "Proofs/VarintGetX86_64Replay",
     "Proofs/YamuxHeaderARM64Replay", "Proofs/YamuxHeaderRISCV64Call",
     "Proofs/YamuxHeaderX86_64Replay", "Reference/PBHead", "Requirements/IdxFindX86_64Equal",
     "Requirements/MsPutRISCV64Equal", "Requirements/OnStreamCloseARM64Equal",
     "Requirements/OnStreamCloseRISCV64Equal", "Requirements/OnStreamCloseX86_64Equal",
     "Requirements/QFin", "Requirements/YamuxEmitPrefix",),
    ("Models/ChunkTakeARM64", "Models/ChunkTakeX86_64", "Models/GSAllocX86_64",
     "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/StreamQueueX86_64",
     "Models/StreamResetARM64", "Models/StreamResetX86_64", "Models/TopicGetScanX86_64Contract",
     "Proofs/VarintGetX86_64Terminal", "Proofs/YamuxHeaderARM64Invocation",
     "Proofs/YamuxHeaderRISCV64Output", "Proofs/YamuxHeaderX86_64Live", "Reference/GSRpc",
     "Reference/PBBytes", "Requirements/HeapFreeX86_64Equal", "Requirements/YamuxEmitMemory",),
    ("Models/ChunkTakeARM64Contract", "Models/ChunkTakeRISCV64Contract",
     "Models/ChunkTakeX86_64Contract", "Models/GSAllocRISCV64Contract",
     "Models/GSPushRISCV64Contract", "Models/GSRpcRISCV64", "Models/PBBytesX86_64",
     "Models/QFinNotifyRISCV64Contract", "Models/StreamResetARM64Contract",
     "Models/StreamResetRISCV64Contract", "Models/StreamResetX86_64Contract",
     "Proofs/YamuxHeaderARM64Locality", "Proofs/YamuxHeaderARM64Registers",
     "Proofs/YamuxHeaderRISCV64Concurrency", "Proofs/YamuxHeaderX86_64Concurrency",
     "Reference/GSSendExt", "Reference/GSSendSub", "Requirements/GSRpc",
     "Requirements/HeapFreeARM64Equal", "Requirements/HeapFreeRISCV64Equal", "Requirements/PBBytes",
     "Requirements/YamuxEmitCalls",),
    ("Models/GSAllocX86_64Contract", "Models/GSRpcRISCV64Contract", "Models/GSSendExtRISCV64",
     "Models/GSSendSubRISCV64", "Models/IdxDelX86_64Contract", "Models/PBBytesX86_64Contract",
     "Models/QFinRISCV64Contract", "Proofs/YamuxHeaderARM64Schedule",
     "Proofs/YamuxHeaderRISCV64LocalCall", "Proofs/YamuxHeaderX86_64Timing",
     "Reference/GossipOutReady", "Requirements/ChunkTakeARM64Equal",
     "Requirements/ChunkTakeRISCV64Equal", "Requirements/ChunkTakeX86_64Equal",
     "Requirements/GSAllocRISCV64Equal", "Requirements/GSPushRISCV64Equal", "Requirements/GSSendExt",
     "Requirements/GSSendSub", "Requirements/StreamResetRISCV64Equal",
     "Requirements/YamuxEmitReceipts",),
    ("Models/GSSendExtRISCV64Contract", "Models/GSSendSubRISCV64Contract",
     "Models/GossipOutReadyRISCV64", "Models/IdxDelX86_64Schedule", "Models/YamuxEmitARM64",
     "Models/YamuxEmitRISCV64", "Models/YamuxEmitX86_64", "Proofs/YamuxHeaderARM64Observed",
     "Proofs/YamuxHeaderRISCV64ClosedCall", "Proofs/YamuxHeaderX86_64Equal",
     "Requirements/GSAllocX86_64Equal", "Requirements/GSRpcRISCV64Equal",
     "Requirements/GossipOutReady", "Requirements/PBBytesX86_64Equal",
     "Requirements/YamuxEmitBoundary",),
    ("Models/StreamQueueX86_64Contract", "Models/YamuxEmitARM64Segments",
     "Models/YamuxEmitRISCV64Trace", "Models/YamuxEmitX86_64Segments",
     "Proofs/YamuxHeaderARM64Ambient", "Proofs/YamuxHeaderRISCV64Timing",
     "Requirements/GSSendExtRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",
     "Requirements/IdxDelX86_64Equal",),
    ("Models/GossipOutReadyRISCV64Contract", "Models/StreamQueueX86_64Schedule",
     "Models/YamuxEmitARM64Trace", "Models/YamuxEmitRISCV64Memory", "Models/YamuxEmitX86_64Trace",
     "Proofs/YamuxHeaderARM64Equal", "Proofs/YamuxHeaderRISCV64Equal",),
    ("Models/YamuxEmitARM64Memory", "Models/YamuxEmitRISCV64Calls", "Models/YamuxEmitX86_64Memory",
     "Requirements/StreamQueueX86_64Equal",),
    ("Models/YamuxEmitARM64Calls", "Models/YamuxEmitRISCV64Space", "Models/YamuxEmitX86_64Calls",),
    ("Models/YamuxEmitARM64Space", "Models/YamuxEmitRISCV64Loan", "Models/YamuxEmitX86_64Space",),
    ("Models/YamuxEmitARM64Loan", "Models/YamuxEmitRISCV64Contract", "Models/YamuxEmitX86_64Loan",),
    ("Models/YamuxEmitARM64Contract", "Models/YamuxEmitX86_64Contract",
     "Requirements/YamuxEmitRISCV64ABI",),
    ("Requirements/YamuxEmitARM64Equal", "Requirements/YamuxEmitRISCV64Equal",
     "Requirements/YamuxEmitX86_64Equal",),
)
SUBMISSION = (
    ("YamuxEmitARM64Bound", "YamuxEmitARM64Effects", "YamuxEmitARM64Timing", "YamuxEmitMemory",
     "YamuxEmitRISCV64Bound", "YamuxEmitRISCV64DecodeISA", "YamuxEmitRISCV64Layout",
     "YamuxEmitRISCV64Timing", "YamuxEmitSchedule", "YamuxEmitX86_64Bound", "YamuxEmitX86_64Effects",
     "YamuxEmitX86_64Timing",),
    ("YamuxEmitARM64Agree", "YamuxEmitARM64Grant0", "YamuxEmitARM64Grant112",
     "YamuxEmitARM64Grant128", "YamuxEmitARM64Grant144", "YamuxEmitARM64Grant16",
     "YamuxEmitARM64Grant160", "YamuxEmitARM64Grant176", "YamuxEmitARM64Grant192",
     "YamuxEmitARM64Grant32", "YamuxEmitARM64Grant48", "YamuxEmitARM64Grant64",
     "YamuxEmitARM64Grant80", "YamuxEmitARM64Grant96", "YamuxEmitARM64Step0", "YamuxEmitARM64Step112",
     "YamuxEmitARM64Step128", "YamuxEmitARM64Step144", "YamuxEmitARM64Step16",
     "YamuxEmitARM64Step160", "YamuxEmitARM64Step176", "YamuxEmitARM64Step192",
     "YamuxEmitARM64Step32", "YamuxEmitARM64Step48", "YamuxEmitARM64Step64", "YamuxEmitARM64Step80",
     "YamuxEmitARM64Step96", "YamuxEmitCompose", "YamuxEmitRISCV64Agree", "YamuxEmitRISCV64Fetch",
     "YamuxEmitRISCV64Retire", "YamuxEmitReceipts", "YamuxEmitX86_64Agree", "YamuxEmitX86_64Step0",
     "YamuxEmitX86_64Step112", "YamuxEmitX86_64Step128", "YamuxEmitX86_64Step144",
     "YamuxEmitX86_64Step16", "YamuxEmitX86_64Step160", "YamuxEmitX86_64Step176",
     "YamuxEmitX86_64Step192", "YamuxEmitX86_64Step208", "YamuxEmitX86_64Step224",
     "YamuxEmitX86_64Step32", "YamuxEmitX86_64Step48", "YamuxEmitX86_64Step64",
     "YamuxEmitX86_64Step80", "YamuxEmitX86_64Step96",),
    ("YamuxEmitARM64Reserve", "YamuxEmitARM64Steps", "YamuxEmitMove", "YamuxEmitRISCV64Decode",
     "YamuxEmitRISCV64Deterministic", "YamuxEmitRISCV64Reserve", "YamuxEmitX86_64Group0",
     "YamuxEmitX86_64Group112", "YamuxEmitX86_64Group128", "YamuxEmitX86_64Group144",
     "YamuxEmitX86_64Group16", "YamuxEmitX86_64Group160", "YamuxEmitX86_64Group176",
     "YamuxEmitX86_64Group192", "YamuxEmitX86_64Group208", "YamuxEmitX86_64Group224",
     "YamuxEmitX86_64Group32", "YamuxEmitX86_64Group48", "YamuxEmitX86_64Group64",
     "YamuxEmitX86_64Group80", "YamuxEmitX86_64Group96", "YamuxEmitX86_64Reserve",),
    ("YamuxEmitARM64Segments", "YamuxEmitARM64Transfer", "YamuxEmitFits", "YamuxEmitRISCV64Boundary",
     "YamuxEmitRISCV64Invoke", "YamuxEmitRISCV64Transfer", "YamuxEmitX86_64Steps",
     "YamuxEmitX86_64Transfer",),
    ("YamuxEmitARM64Deterministic", "YamuxEmitRISCV64Memory", "YamuxEmitRISCV64Space",
     "YamuxEmitReady", "YamuxEmitX86_64Segments",),
    ("YamuxEmitARM64Invoke", "YamuxEmitARM64Safe", "YamuxEmitRISCV64Applied", "YamuxEmitRISCV64Ops",
     "YamuxEmitRISCV64Receipt", "YamuxEmitRISCV64Safe", "YamuxEmitX86_64Deterministic",
     "YamuxEmitX86_64Safe",),
    ("YamuxEmitARM64Space", "YamuxEmitRISCV64Bridge", "YamuxEmitRISCV64Frame",
     "YamuxEmitRISCV64Recorded", "YamuxEmitX86_64Invoke",),
    ("YamuxEmitARM64Applied", "YamuxEmitARM64Receipt", "YamuxEmitRISCV64Control",
     "YamuxEmitRISCV64Costs", "YamuxEmitRISCV64Delta", "YamuxEmitX86_64Space",),
    ("YamuxEmitARM64Bridge", "YamuxEmitRISCV64Invariant", "YamuxEmitRISCV64Link",
     "YamuxEmitX86_64Applied", "YamuxEmitX86_64Receipt",),
    ("YamuxEmitARM64Costs", "YamuxEmitARM64Storage", "YamuxEmitRISCV64Branch",
     "YamuxEmitRISCV64Carry", "YamuxEmitX86_64Bridge",),
    ("YamuxEmitARM64Spills", "YamuxEmitRISCV64Words", "YamuxEmitX86_64Costs",
     "YamuxEmitX86_64Storage",),
    ("YamuxEmitARM64Invariant", "YamuxEmitRISCV64Bytes", "YamuxEmitRISCV64PathBoth",
     "YamuxEmitRISCV64PathCloseCall", "YamuxEmitRISCV64PathCloseFull", "YamuxEmitRISCV64PathDataFull",
     "YamuxEmitRISCV64PathEmpty", "YamuxEmitRISCV64PathFinSent", "YamuxEmitRISCV64PathNoFin",
     "YamuxEmitRISCV64PathNormal", "YamuxEmitRISCV64PathOne", "YamuxEmitRISCV64PathOpenCallNo",
     "YamuxEmitRISCV64PathOpenCallYes", "YamuxEmitRISCV64PathOpenFull", "YamuxEmitRISCV64PathReady",
     "YamuxEmitRISCV64PathResetCall", "YamuxEmitRISCV64PathResetFull", "YamuxEmitRISCV64PathSmall",
     "YamuxEmitRISCV64PathStalled", "YamuxEmitRISCV64PathStart", "YamuxEmitRISCV64PathTakeCallNo",
     "YamuxEmitRISCV64PathTakeCallYes", "YamuxEmitRISCV64PathUpdateCall",
     "YamuxEmitRISCV64PathUpdateFull", "YamuxEmitRISCV64PathWriteCall", "YamuxEmitRISCV64Restore",
     "YamuxEmitX86_64Spills",),
    ("YamuxEmitARM64Carry", "YamuxEmitRISCV64Header", "YamuxEmitRISCV64PathLeave",
     "YamuxEmitRISCV64PathOpenCall", "YamuxEmitRISCV64PathTakeCall", "YamuxEmitX86_64Invariant",),
    ("YamuxEmitARM64Flags", "YamuxEmitRISCV64Copy102", "YamuxEmitRISCV64Copy157",
     "YamuxEmitRISCV64Copy232", "YamuxEmitRISCV64Copy286", "YamuxEmitRISCV64Copy48",
     "YamuxEmitX86_64Carry",),
    ("YamuxEmitARM64Words", "YamuxEmitRISCV64PathAck", "YamuxEmitRISCV64PathAdvance",
     "YamuxEmitRISCV64PathCloseDone", "YamuxEmitRISCV64PathResetDone", "YamuxEmitRISCV64PathSynOnly",
     "YamuxEmitRISCV64PathUpdateDone", "YamuxEmitX86_64Observations",),
    ("YamuxEmitARM64Bytes", "YamuxEmitARM64PathBoth", "YamuxEmitARM64PathCloseCall",
     "YamuxEmitARM64PathCloseFull", "YamuxEmitARM64PathDataFull", "YamuxEmitARM64PathEmpty",
     "YamuxEmitARM64PathFinSent", "YamuxEmitARM64PathLeave", "YamuxEmitARM64PathNoFin",
     "YamuxEmitARM64PathNormal", "YamuxEmitARM64PathOne", "YamuxEmitARM64PathOpenCall",
     "YamuxEmitARM64PathOpenFull", "YamuxEmitARM64PathReady", "YamuxEmitARM64PathResetCall",
     "YamuxEmitARM64PathResetFull", "YamuxEmitARM64PathSmall", "YamuxEmitARM64PathStalled",
     "YamuxEmitARM64PathStart", "YamuxEmitARM64PathTakeCall", "YamuxEmitARM64PathUpdateCall",
     "YamuxEmitARM64PathUpdateFull", "YamuxEmitARM64PathWriteCall", "YamuxEmitRISCV64Verified",
     "YamuxEmitX86_64Flags",),
    ("YamuxEmitARM64Header", "YamuxEmitRISCV64Equal", "YamuxEmitX86_64Words",),
    ("YamuxEmitARM64PathAck", "YamuxEmitARM64PathAdvance", "YamuxEmitARM64PathCloseDone",
     "YamuxEmitARM64PathResetDone", "YamuxEmitARM64PathSynOnly", "YamuxEmitARM64PathUpdateDone",
     "YamuxEmitX86_64Bytes", "YamuxEmitX86_64PathBoth", "YamuxEmitX86_64PathCloseCall",
     "YamuxEmitX86_64PathCloseFull", "YamuxEmitX86_64PathDataFull", "YamuxEmitX86_64PathEmpty",
     "YamuxEmitX86_64PathFinSent", "YamuxEmitX86_64PathLeave", "YamuxEmitX86_64PathNoFin",
     "YamuxEmitX86_64PathNormal", "YamuxEmitX86_64PathOne", "YamuxEmitX86_64PathOpenCall",
     "YamuxEmitX86_64PathOpenFull", "YamuxEmitX86_64PathReady", "YamuxEmitX86_64PathResetCall",
     "YamuxEmitX86_64PathResetFull", "YamuxEmitX86_64PathSmall", "YamuxEmitX86_64PathStalled",
     "YamuxEmitX86_64PathStart", "YamuxEmitX86_64PathTakeCall", "YamuxEmitX86_64PathUpdateCall",
     "YamuxEmitX86_64PathUpdateFull", "YamuxEmitX86_64PathWriteCall",),
    ("YamuxEmitARM64Verified", "YamuxEmitX86_64Header",),
    ("YamuxEmitARM64Equal", "YamuxEmitX86_64PathAck", "YamuxEmitX86_64PathAdvance",
     "YamuxEmitX86_64PathCloseDone", "YamuxEmitX86_64PathResetDone", "YamuxEmitX86_64PathSynOnly",
     "YamuxEmitX86_64PathUpdateDone",),
    ("YamuxEmitX86_64Verified",),
    ("YamuxEmitX86_64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+EthLib.Networking.Libp2p.Yamux", "+EthLib.Networking.Encoding.Uvarint", "+X86.Effects", "+X86.Theorems", "+X86.SoftFloat", "+Arm64.Trusted.ISA.Float",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.YamuxEmit" then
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
    if len(prior) != 9417:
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
        filename = f"YamuxEmit{isa}Equal"
        prefix = f"Libp2p.YamuxEmit.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="yamux-emit-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
