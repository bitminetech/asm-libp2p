#!/usr/bin/env python3
"""Check the Mplex message emission Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/mplex-emit")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "dd18d5bdaa450e3bc33b9ba399af03e9441221e8"
PRIOR_CANDIDATE = "d6064933124b6519eceadf6ff84582ea8a5f64ff"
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
     "QStreamOfRISCV64Interleavings", "RISCV64FFlags", "ShellClockX86_64Arithmetic",
     "ShellClockX86_64LinuxEffect", "ShellLayoutReference", "StreamResetARM64Steps",
     "StreamResetRISCV64Decode",),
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
     "Models/VarintPutARM64", "Proofs/VarintPutRISCV64Concurrency", "Reference/AllocSlot",
     "Reference/AppStream", "Reference/GsReady", "Reference/Hash", "Reference/HeapFree",
     "Reference/IdLess", "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs",
     "Reference/McSent", "Reference/MplexHeader", "Reference/MsPut", "Reference/MuxRst",
     "Reference/PBSize", "Reference/PeerOther", "Reference/PeerRelease", "Reference/QStreamBind",
     "Reference/SeenArgs", "Reference/ShellClock", "Reference/ShellEvent", "Reference/ShellLayout",
     "Reference/TopicTidy", "Reference/VarintGet", "Requirements/VarintPutX86_64",),
    ("Models/AllocSlotARM64", "Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64",
     "Models/McSentX86_64", "Models/MplexHeaderARM64", "Models/MsPutX86_64",
     "Models/MuxRstRISCV64RAM", "Models/PeerOtherX86_64", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/ShellClockX86_64Linux", "Models/VarintGet",
     "Proofs/HandleX86_64Steps", "Proofs/MplexHeader", "Proofs/MplexHeaderRISCV64Concurrency",
     "Proofs/TopicTidyRISCV64Decode", "Proofs/VarintGetReference", "Proofs/VarintPutARM64",
     "Reference/ChunkTake", "Reference/GSAlloc", "Reference/GSPush", "Reference/IdxFind",
     "Reference/OnStreamClose", "Reference/PeerEvict", "Reference/QStreamOf",
     "Reference/StreamRemoteFin", "Reference/StreamReset", "Reference/TopicFind",
     "Requirements/HeapFree", "Requirements/IdLessRISCV64",),
    ("Models/AllocSlotARM64Contract", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64",
     "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/TopicFindX86_64", "Proofs/MplexHeaderARM64",
     "Proofs/MplexHeaderRISCV64Execution", "Proofs/MplexHeaderX86_64", "Proofs/TopicTidyRISCV64Steps",
     "Proofs/VarintGetLoop", "Proofs/VarintPutARM64Concurrency", "Reference/IdxDel",
     "Reference/MplexEmit", "Reference/QFin", "Reference/SeenFind", "Reference/StreamQueue",
     "Requirements/ChunkTake", "Requirements/GSAlloc", "Requirements/GSPush",
     "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstRISCV64",
     "Requirements/QStreamOfRISCV64", "Requirements/StreamRemoteFin", "Requirements/StreamReset",),
    ("Models/ChunkTakeRISCV64", "Models/GSAllocRISCV64", "Models/GSPushRISCV64",
     "Models/HeapFreeRISCV64", "Models/HeapFreeX86_64", "Models/IdxDelX86_64",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64", "Models/QFinRISCV64",
     "Models/QStreamOfRISCV64Schedule", "Models/StreamResetRISCV64", "Models/TopicFindX86_64Contract",
     "Proofs/MplexHeaderARM64Concurrency", "Proofs/MplexHeaderX86_64Concurrency",
     "Proofs/VarintGetX86_64", "Reference/PBVarint", "Requirements/AllocSlotARM64Equal",
     "Requirements/IdxDel", "Requirements/MplexEmit", "Requirements/MplexHeaderRISCV64Equal",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/QFinNotify", "Requirements/StreamQueue", "Requirements/VarintPutARM64",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Models/TopicGetScanX86_64", "Proofs/MplexHeaderRISCV64Equal",
     "Proofs/VarintGetX86_64Replay", "Reference/PBHead", "Requirements/IdxFindX86_64Equal",
     "Requirements/MplexEmitPrefix", "Requirements/MplexHeaderARM64Equal",
     "Requirements/MplexHeaderX86_64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/QFin",),
    ("Models/ChunkTakeARM64", "Models/ChunkTakeX86_64", "Models/GSAllocX86_64",
     "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/StreamQueueX86_64",
     "Models/StreamResetARM64", "Models/StreamResetX86_64", "Models/TopicGetScanX86_64Contract",
     "Proofs/MplexHeaderARM64Equal", "Proofs/MplexHeaderX86_64Equal",
     "Proofs/VarintGetX86_64Terminal", "Reference/GSRpc", "Reference/PBBytes",
     "Requirements/HeapFreeX86_64Equal", "Requirements/MplexEmitMemory",),
    ("Models/ChunkTakeARM64Contract", "Models/ChunkTakeRISCV64Contract",
     "Models/ChunkTakeX86_64Contract", "Models/GSAllocRISCV64Contract",
     "Models/GSPushRISCV64Contract", "Models/GSRpcRISCV64", "Models/PBBytesX86_64",
     "Models/QFinNotifyRISCV64Contract", "Models/StreamResetARM64Contract",
     "Models/StreamResetRISCV64Contract", "Models/StreamResetX86_64Contract", "Reference/GSSendExt",
     "Reference/GSSendSub", "Requirements/GSRpc", "Requirements/HeapFreeARM64Equal",
     "Requirements/HeapFreeRISCV64Equal", "Requirements/MplexEmitCalls", "Requirements/PBBytes",),
    ("Models/GSAllocX86_64Contract", "Models/GSRpcRISCV64Contract", "Models/GSSendExtRISCV64",
     "Models/GSSendSubRISCV64", "Models/IdxDelX86_64Contract", "Models/PBBytesX86_64Contract",
     "Models/QFinRISCV64Contract", "Reference/GossipOutReady", "Requirements/ChunkTakeARM64Equal",
     "Requirements/ChunkTakeRISCV64Equal", "Requirements/ChunkTakeX86_64Equal",
     "Requirements/GSAllocRISCV64Equal", "Requirements/GSPushRISCV64Equal", "Requirements/GSSendExt",
     "Requirements/GSSendSub", "Requirements/MplexEmitReceipts",
     "Requirements/StreamResetRISCV64Equal",),
    ("Models/GSSendExtRISCV64Contract", "Models/GSSendSubRISCV64Contract",
     "Models/GossipOutReadyRISCV64", "Models/IdxDelX86_64Schedule", "Models/MplexEmitARM64",
     "Models/MplexEmitRISCV64", "Models/MplexEmitX86_64", "Requirements/GSAllocX86_64Equal",
     "Requirements/GSRpcRISCV64Equal", "Requirements/GossipOutReady",
     "Requirements/MplexEmitBoundary", "Requirements/PBBytesX86_64Equal",),
    ("Models/MplexEmitARM64Segments", "Models/MplexEmitRISCV64Trace",
     "Models/MplexEmitX86_64Segments", "Models/StreamQueueX86_64Contract",
     "Requirements/GSSendExtRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",
     "Requirements/IdxDelX86_64Equal",),
    ("Models/GossipOutReadyRISCV64Contract", "Models/MplexEmitARM64Trace",
     "Models/MplexEmitRISCV64Memory", "Models/MplexEmitX86_64Trace",
     "Models/StreamQueueX86_64Schedule",),
    ("Models/MplexEmitARM64Memory", "Models/MplexEmitRISCV64Calls", "Models/MplexEmitX86_64Memory",
     "Requirements/StreamQueueX86_64Equal",),
    ("Models/MplexEmitARM64Calls", "Models/MplexEmitRISCV64Space", "Models/MplexEmitX86_64Calls",),
    ("Models/MplexEmitARM64Space", "Models/MplexEmitRISCV64Loan", "Models/MplexEmitX86_64Space",),
    ("Models/MplexEmitARM64Loan", "Models/MplexEmitRISCV64Contract", "Models/MplexEmitX86_64Loan",),
    ("Models/MplexEmitARM64Contract", "Models/MplexEmitX86_64Contract",
     "Requirements/MplexEmitRISCV64ABI",),
    ("Requirements/MplexEmitARM64Equal", "Requirements/MplexEmitRISCV64Equal",
     "Requirements/MplexEmitX86_64Equal",),
)
SUBMISSION = (
    ("MplexEmitARM64Effects", "MplexEmitARM64Timing", "MplexEmitBounds", "MplexEmitMemory",
     "MplexEmitRISCV64DecodeISA", "MplexEmitRISCV64Layout", "MplexEmitRISCV64Timing",
     "MplexEmitX86_64Effects", "MplexEmitX86_64Timing",),
    ("MplexEmitARM64Agree", "MplexEmitARM64Costs", "MplexEmitARM64Grant0", "MplexEmitARM64Grant112",
     "MplexEmitARM64Grant128", "MplexEmitARM64Grant16", "MplexEmitARM64Grant32",
     "MplexEmitARM64Grant48", "MplexEmitARM64Grant64", "MplexEmitARM64Grant80",
     "MplexEmitARM64Grant96", "MplexEmitARM64Length", "MplexEmitARM64Step0", "MplexEmitARM64Step112",
     "MplexEmitARM64Step128", "MplexEmitARM64Step16", "MplexEmitARM64Step32", "MplexEmitARM64Step48",
     "MplexEmitARM64Step64", "MplexEmitARM64Step80", "MplexEmitARM64Step96", "MplexEmitDigits",
     "MplexEmitRISCV64Agree", "MplexEmitRISCV64Costs", "MplexEmitRISCV64Fetch",
     "MplexEmitRISCV64Length", "MplexEmitRISCV64Retire", "MplexEmitSchedule", "MplexEmitX86_64Agree",
     "MplexEmitX86_64Costs", "MplexEmitX86_64Length", "MplexEmitX86_64Step0",
     "MplexEmitX86_64Step112", "MplexEmitX86_64Step128", "MplexEmitX86_64Step144",
     "MplexEmitX86_64Step16", "MplexEmitX86_64Step160", "MplexEmitX86_64Step32",
     "MplexEmitX86_64Step48", "MplexEmitX86_64Step64", "MplexEmitX86_64Step80",
     "MplexEmitX86_64Step96",),
    ("MplexEmitARM64Reserve", "MplexEmitARM64Steps", "MplexEmitCompose", "MplexEmitDecimal",
     "MplexEmitName", "MplexEmitRISCV64Decode", "MplexEmitRISCV64Reserve", "MplexEmitReady",
     "MplexEmitReceipts", "MplexEmitX86_64Group0", "MplexEmitX86_64Group112",
     "MplexEmitX86_64Group128", "MplexEmitX86_64Group144", "MplexEmitX86_64Group16",
     "MplexEmitX86_64Group160", "MplexEmitX86_64Group32", "MplexEmitX86_64Group48",
     "MplexEmitX86_64Group64", "MplexEmitX86_64Group80", "MplexEmitX86_64Group96",
     "MplexEmitX86_64Reserve",),
    ("MplexEmitARM64Deterministic", "MplexEmitARM64Segments", "MplexEmitARM64Transfer",
     "MplexEmitMove", "MplexEmitRISCV64Boundary", "MplexEmitRISCV64Deterministic",
     "MplexEmitRISCV64Transfer", "MplexEmitX86_64Deterministic", "MplexEmitX86_64Steps",
     "MplexEmitX86_64Transfer",),
    ("MplexEmitARM64Invoke", "MplexEmitFits", "MplexEmitRISCV64Invoke", "MplexEmitRISCV64Memory",
     "MplexEmitX86_64Invoke", "MplexEmitX86_64Segments",),
    ("MplexEmitARM64Permissions", "MplexEmitARM64Walk", "MplexEmitRISCV64Ops",
     "MplexEmitRISCV64Space", "MplexEmitRISCV64Walk", "MplexEmitX86_64Space", "MplexEmitX86_64Walk",),
    ("MplexEmitARM64Safe", "MplexEmitARM64Space", "MplexEmitRISCV64Applied", "MplexEmitRISCV64Frame",
     "MplexEmitRISCV64Receipt", "MplexEmitRISCV64Recorded", "MplexEmitRISCV64Safe",
     "MplexEmitX86_64Applied", "MplexEmitX86_64Receipt", "MplexEmitX86_64Safe",),
    ("MplexEmitARM64Applied", "MplexEmitARM64Receipt", "MplexEmitRISCV64Bridge",
     "MplexEmitRISCV64Control", "MplexEmitRISCV64Delta", "MplexEmitX86_64Bridge",),
    ("MplexEmitARM64Bridge", "MplexEmitRISCV64Invariant", "MplexEmitRISCV64Link",
     "MplexEmitX86_64Storage",),
    ("MplexEmitARM64Storage", "MplexEmitRISCV64Branch", "MplexEmitRISCV64Carry",
     "MplexEmitX86_64Spills",),
    ("MplexEmitARM64Spills", "MplexEmitRISCV64Words", "MplexEmitX86_64Invariant",),
    ("MplexEmitARM64Invariant", "MplexEmitRISCV64Bytes", "MplexEmitRISCV64PathAdvance",
     "MplexEmitRISCV64PathBoth", "MplexEmitRISCV64PathCloseCall", "MplexEmitRISCV64PathCloseFull",
     "MplexEmitRISCV64PathDataFull", "MplexEmitRISCV64PathEmpty", "MplexEmitRISCV64PathFinSent",
     "MplexEmitRISCV64PathNoFin", "MplexEmitRISCV64PathNormal", "MplexEmitRISCV64PathOne",
     "MplexEmitRISCV64PathOpenFull", "MplexEmitRISCV64PathReady", "MplexEmitRISCV64PathRemote",
     "MplexEmitRISCV64PathResetCall", "MplexEmitRISCV64PathResetFull", "MplexEmitRISCV64PathStart",
     "MplexEmitRISCV64PathTakeCall", "MplexEmitRISCV64PathWriteCallNo",
     "MplexEmitRISCV64PathWriteCallYes", "MplexEmitRISCV64Restore", "MplexEmitX86_64Carry",),
    ("MplexEmitARM64Carry", "MplexEmitRISCV64Loop", "MplexEmitRISCV64PathLeave",
     "MplexEmitRISCV64PathWriteCall", "MplexEmitX86_64Observations",),
    ("MplexEmitARM64Flags", "MplexEmitRISCV64Copy", "MplexEmitRISCV64Digit", "MplexEmitX86_64Flags",),
    ("MplexEmitARM64Words", "MplexEmitRISCV64Format", "MplexEmitRISCV64Load", "MplexEmitX86_64Words",),
    ("MplexEmitARM64Bytes", "MplexEmitARM64PathAdvance", "MplexEmitARM64PathBoth",
     "MplexEmitARM64PathCloseCall", "MplexEmitARM64PathCloseFull", "MplexEmitARM64PathDataFull",
     "MplexEmitARM64PathEmpty", "MplexEmitARM64PathFinSent", "MplexEmitARM64PathLeave",
     "MplexEmitARM64PathNoFin", "MplexEmitARM64PathNormal", "MplexEmitARM64PathOne",
     "MplexEmitARM64PathOpenFull", "MplexEmitARM64PathReady", "MplexEmitARM64PathRemote",
     "MplexEmitARM64PathResetCall", "MplexEmitARM64PathResetFull", "MplexEmitARM64PathStart",
     "MplexEmitARM64PathTakeCall", "MplexEmitARM64PathWriteCall", "MplexEmitRISCV64StartOpen",
     "MplexEmitRISCV64Wire", "MplexEmitX86_64Bytes", "MplexEmitX86_64PathAdvance",
     "MplexEmitX86_64PathBoth", "MplexEmitX86_64PathCloseCall", "MplexEmitX86_64PathCloseFull",
     "MplexEmitX86_64PathDataFull", "MplexEmitX86_64PathEmpty", "MplexEmitX86_64PathFinSent",
     "MplexEmitX86_64PathLeave", "MplexEmitX86_64PathNoFin", "MplexEmitX86_64PathNormal",
     "MplexEmitX86_64PathOne", "MplexEmitX86_64PathOpenFull", "MplexEmitX86_64PathReady",
     "MplexEmitX86_64PathRemote", "MplexEmitX86_64PathResetCall", "MplexEmitX86_64PathResetFull",
     "MplexEmitX86_64PathStart", "MplexEmitX86_64PathTakeCall", "MplexEmitX86_64PathWriteCall",),
    ("MplexEmitARM64Loop", "MplexEmitRISCV64PathCloseDone", "MplexEmitRISCV64PathOpenCall",
     "MplexEmitRISCV64PathPublish", "MplexEmitRISCV64PathResetDone", "MplexEmitRISCV64Send",
     "MplexEmitX86_64Loop",),
    ("MplexEmitARM64Copy", "MplexEmitARM64Digit", "MplexEmitRISCV64PathOpenDone",
     "MplexEmitX86_64Copy", "MplexEmitX86_64Digit",),
    ("MplexEmitARM64Format", "MplexEmitARM64Load", "MplexEmitRISCV64Verified",
     "MplexEmitX86_64Format", "MplexEmitX86_64Load",),
    ("MplexEmitARM64StartOpen", "MplexEmitARM64Wire", "MplexEmitRISCV64Equal",
     "MplexEmitX86_64StartOpen", "MplexEmitX86_64Wire",),
    ("MplexEmitARM64PathCloseDone", "MplexEmitARM64PathOpenCall", "MplexEmitARM64PathPublish",
     "MplexEmitARM64PathResetDone", "MplexEmitARM64Send", "MplexEmitX86_64PathCloseDone",
     "MplexEmitX86_64PathOpenCall", "MplexEmitX86_64PathPublish", "MplexEmitX86_64PathResetDone",
     "MplexEmitX86_64Send",),
    ("MplexEmitARM64PathOpenDone", "MplexEmitX86_64PathOpenDone",),
    ("MplexEmitARM64Verified", "MplexEmitX86_64Verified",),
    ("MplexEmitARM64Equal", "MplexEmitX86_64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.MplexEmit" then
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
    if len(prior) != 9661:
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
        filename = f"MplexEmit{isa}Equal"
        prefix = f"Libp2p.MplexEmit.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="mplex-emit-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
