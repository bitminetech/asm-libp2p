#!/usr/bin/env python3
"""Check the outbound dial Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/on-dial")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "479deef73f40e4255a826eaa9a5dbb24e37f2577"
PRIOR_CANDIDATE = "4d8860c11b1044e356cdb4a0c0949657b861ef68"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("AllocSlotRISCV64Decode", "AllocSlotRISCV64Interleavings", "AllocSlotReference",
     "AllocSlotX86_64Steps", "BehaviourPenaltyRISCV64Decode", "ConnFreeARM64Steps",
     "ConnFreeRISCV64Decode", "ConnFreeX86_64Steps", "ConnNewRISCV64Decode", "GSAllocReference",
     "HeapAllocARM64Steps", "HeapAllocRISCV64Decode", "HeapAllocReference", "HeapFreeARM64Steps",
     "HeapFreeMetadata", "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique", "IdLessRISCV64Decode",
     "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxAddReduction", "IdxFindLayout",
     "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode", "MsPutRISCV64Decode",
     "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps", "MuxRstRISCV64Decode",
     "MuxRstRISCV64Interleavings", "MuxRstRISCV64RAM", "OnStreamCloseRISCV64Decode",
     "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference", "OnStreamCloseX86_64Steps",
     "PeerConnsRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerOtherX86_64Steps", "PeerReleaseRISCV64Decode", "PeerReleaseRISCV64Interleavings",
     "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QFinRISCV64Decode",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "ShellLayoutReference", "StreamResetARM64Steps", "StreamResetRISCV64Decode",),
    ("AllocSlotRISCV64Fetch", "AllocSlotRISCV64Steps", "AllocSlotX86_64Locality",
     "AllocSlotX86_64Segments", "BehaviourPenaltyRISCV64Fetch", "ConnFreeARM64Segments",
     "ConnFreeRISCV64Fetch", "ConnFreeRISCV64Unique", "ConnFreeX86_64Segments", "ConnNewRISCV64Fetch",
     "ConnNewReference", "ConnNewX86_64Steps", "GSAllocX86_64Effects", "HeapAllocARM64Segments",
     "HeapAllocRISCV64Fetch", "HeapAllocRISCV64Unique", "HeapAllocX86_64Effects",
     "HeapFreeARM64Segments", "HeapFreeFields", "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch",
     "IdxAddARM64Frame", "IdxDelReference", "IdxDelX86_64Effects", "IdxFindBounds",
     "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "McSentX86_64Steps", "MsPutRISCV64Fetch",
     "MsPutRISCV64Steps", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch",
     "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps",
     "PeerEvictARM64Segments", "PeerEvictX86_64Segments", "PeerReleaseRISCV64Fetch",
     "PeerReleaseRISCV64Steps", "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch",
     "SeenFindReference", "ShellLayoutARM64Steps", "StreamQueueX86_64Effects",
     "StreamResetARM64Segments", "StreamResetRISCV64Fetch", "StreamResetRISCV64Unique",),
    ("AllocSlotARM64Steps", "AllocSlotRISCV64RAM", "AllocSlotX86_64Memory", "AllocSlotX86_64Schedule",
     "BehaviourPenaltyRISCV64Retire", "ConnNewX86_64Segments", "GSAllocX86_64Part0",
     "GSAllocX86_64Part1", "GSAllocX86_64Part2", "HeapAllocX86_64Part0", "HeapAllocX86_64Part1",
     "HeapAllocX86_64Part2", "HeapFreeWords", "HeapFreeX86_64Effect", "IdLessRISCV64Boundary",
     "IdxDelBounds", "IdxDelX86_64Part0", "IdxDelX86_64Part1", "IdxDelX86_64Part2", "IdxFindAccess",
     "IdxFindRISCV64RAM", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "ListOutboundRISCV64Steps",
     "MsPutRISCV64RAM", "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps",
     "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready", "PeerConnsRISCV64RAM",
     "PeerReleaseARM64Steps", "PeerReleaseRISCV64RAM", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "StreamQueueX86_64Steps",),
    ("AllocSlotARM64Frame", "AllocSlotARM64Schedule", "AllocSlotRISCV64Boundary",
     "AllocSlotX86_64Clear", "ConnFreeFields", "ConnFreeRISCV64Boundary", "ConnNewARM64Steps",
     "ConnNewRISCV64Boundary", "GSAllocWords", "GSAllocX86_64Steps", "HeapAllocRISCV64Boundary",
     "HeapAllocWords", "HeapAllocX86_64Steps", "HeapFreeRISCV64Boundary", "HeapFreeX86_64Steps0",
     "HeapFreeX86_64Steps1", "HeapFreeX86_64Steps2", "IdLessRISCV64Support", "IdxDelX86_64Length",
     "IdxDelX86_64Steps", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "MsPutRISCV64Boundary",
     "MuxRstRISCV64Support", "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary",
     "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule", "PeerReleaseRISCV64Boundary",
     "QEventRISCV64Support", "QFinRISCV64Boundary", "QStreamOfRISCV64Support", "SeenFindTransport",
     "StreamQueueX86_64Segments", "StreamResetFields", "StreamResetRISCV64Boundary",),
    ("AllocSlotARM64Memory", "AllocSlotRISCV64Locality", "AllocSlotX86_64Visit",
     "ConnNewARM64Segments", "ConnNewWrites", "GSAllocX86_64Segments", "HeapAllocRISCV64Safe",
     "HeapAllocX86_64Segments", "HeapFreeX86_64Steps", "IdxDelX86_64Segments",
     "IdxFindRISCV64Locality", "IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary",
     "MsPutRISCV64Locality", "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality",
     "PeerReleaseARM64Loop", "PeerReleaseRISCV64Locality", "StreamQueueReference", "StreamResetView",),
    ("AllocSlotARM64Clear", "AllocSlotRISCV64Path", "AllocSlotX86_64Loop", "HeapFreeX86_64Segments",
     "IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "MsPutRISCV64Path",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "PeerReleaseRISCV64Path",
     "StreamQueueInputs", "StreamResetTrailer",),
    ("AllocSlotARM64Visit", "AllocSlotRISCV64Observations", "AllocSlotRISCV64Scalar",
     "AllocSlotX86_64Call", "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar",
     "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsPutRISCV64Observations",
     "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar",
     "PeerReleaseARM64Equal", "PeerReleaseRISCV64Observations", "PeerReleaseRISCV64Scalar",),
    ("AllocSlotARM64Loop", "AllocSlotRISCV64Ops", "AllocSlotX86_64Equal", "IdxFindRISCV64Ops",
     "KeepOutboundRISCV64Access", "MsPutRISCV64Branches", "MsPutRISCV64Ops",
     "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",
     "PeerReleaseRISCV64State",),
    ("AllocSlotARM64Call", "AllocSlotRISCV64Store", "ConnFreeRISCV64Memory", "ConnNewRISCV64Memory",
     "HeapAllocARM64Memory", "HeapAllocRISCV64Memory", "HeapFreeARM64Memory", "HeapFreeRISCV64Memory",
     "IdxDelX86_64Memory", "KeepOutboundRISCV64Memory", "MsPutRISCV64Store",
     "OnStreamCloseRISCV64Return", "PeerEvictX86_64Setup", "QFinRISCV64Ops",
     "StreamResetRISCV64Memory",),
    ("AllocSlotARM64Equal", "AllocSlotRISCV64Return", "ConnFreeRISCV64Ops", "ConnNewRISCV64Ops",
     "GSAllocX86_64Memory", "HeapAllocARM64Back", "HeapAllocARM64Safe", "HeapAllocRISCV64Ops",
     "HeapAllocX86_64Memory", "HeapFreeARM64ABI", "HeapFreeARM64Entry", "HeapFreeARM64Flags",
     "HeapFreeARM64Probe", "HeapFreeARM64Top", "HeapFreeRISCV64Ops", "HeapFreeX86_64Memory",
     "IdxDelX86_64Frame", "KeepOutboundRISCV64BranchOps", "MsPutRISCV64Return",
     "OnStreamCloseRISCV64Ops", "PeerEvictX86_64Visit", "StreamResetRISCV64Ops",),
    ("AllocSlotRISCV64Clear", "ConnFreeRISCV64Recorded", "ConnNewRISCV64Recorded",
     "GSAllocX86_64Back", "GSAllocX86_64Safe", "HeapAllocARM64Advance", "HeapAllocARM64Exhausted",
     "HeapAllocARM64Finish", "HeapAllocARM64Grow", "HeapAllocARM64Ready", "HeapAllocARM64Split",
     "HeapAllocARM64Start", "HeapAllocARM64Take", "HeapAllocARM64TakeNext", "HeapAllocARM64Toolarge",
     "HeapAllocRISCV64Recorded", "HeapAllocX86_64Back", "HeapAllocX86_64Safe",
     "HeapFreeARM64Detach00", "HeapFreeARM64Detach01", "HeapFreeARM64Detach10",
     "HeapFreeARM64Detach11", "HeapFreeARM64Insert0", "HeapFreeARM64Insert1", "HeapFreeARM64Setup",
     "HeapFreeRISCV64Recorded", "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1",
     "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1", "HeapFreeX86_64Leave", "HeapFreeX86_64Parts",
     "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1", "HeapFreeX86_64Setup", "HeapFreeX86_64Top0",
     "HeapFreeX86_64Top1", "IdxDelX86_64Init", "IdxDelX86_64Rounds", "MsPutRISCV64Loop",
     "StreamResetRISCV64Recorded",),
    ("AllocSlotRISCV64Found", "ConnNewRISCV64Delta", "GSAllocX86_64Advance", "GSAllocX86_64Exhausted",
     "GSAllocX86_64Finish", "GSAllocX86_64Grow", "GSAllocX86_64Init", "GSAllocX86_64Ready",
     "GSAllocX86_64Split", "GSAllocX86_64Start", "GSAllocX86_64Take", "GSAllocX86_64TakeNext",
     "GSAllocX86_64Toolarge", "HeapAllocARM64Equal", "HeapAllocRISCV64Branch",
     "HeapAllocX86_64Advance", "HeapAllocX86_64Exhausted", "HeapAllocX86_64Finish",
     "HeapAllocX86_64Grow", "HeapAllocX86_64Ready", "HeapAllocX86_64Split", "HeapAllocX86_64Start",
     "HeapAllocX86_64Take", "HeapAllocX86_64TakeNext", "HeapAllocX86_64Toolarge", "HeapFreeARM64Walk",
     "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar", "HeapFreeX86_64Detach00",
     "HeapFreeX86_64Detach01", "HeapFreeX86_64Detach10", "HeapFreeX86_64Detach11",
     "HeapFreeX86_64Promote", "IdxDelX86_64Bytes", "MsPutRISCV64Setup", "StreamResetRISCV64Branch",),
    ("AllocSlotRISCV64Loop", "GSAllocX86_64Equal", "HeapAllocX86_64Equal", "HeapFreeARM64Equal",
     "HeapFreeRISCV64Loop", "HeapFreeX86_64Walk", "IdxDelX86_64Hash", "MsPutRISCV64Call",),
    ("AllocSlotRISCV64Call", "ConnFreeARM64Memory", "HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1",
     "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00",
     "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11",
     "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0",
     "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0",
     "HeapFreeRISCV64Top1", "HeapFreeX86_64Equal", "IdxDelX86_64Start", "MsPutRISCV64Equal",
     "StreamResetARM64Memory",),
    ("AllocSlotRISCV64Equal", "ConnFreeARM64Setup", "ConnFreeX86_64Memory", "HeapAllocRISCV64Ready",
     "HeapFreeRISCV64Walk", "IdxDelX86_64Probe", "StreamResetARM64Setup",),
    ("ConnFreeARM64Call", "ConnFreeX86_64Setup", "ConnNewARM64Memory", "HeapAllocRISCV64Control",
     "HeapFreeRISCV64Finish", "IdxDelX86_64Occupied",),
    ("ConnFreeARM64Restore", "ConnFreeX86_64Call", "ConnNewARM64Return", "ConnNewARM64Start",
     "HeapAllocRISCV64Frame", "HeapFreeRISCV64Safety", "IdxDelX86_64Finish", "IdxDelX86_64Jumps",),
    ("ConnFreeARM64Equal", "ConnFreeX86_64Restore", "ConnNewARM64Select", "HeapAllocRISCV64Advance",
     "HeapAllocRISCV64Exhausted", "HeapAllocRISCV64Finish", "HeapAllocRISCV64Grow",
     "HeapAllocRISCV64Large", "HeapAllocRISCV64Select", "HeapAllocRISCV64Split",
     "HeapAllocRISCV64Start", "HeapAllocRISCV64Take", "HeapAllocRISCV64TakeNext",
     "HeapFreeRISCV64Equal", "IdxDelX86_64Advance",),
    ("ConnFreeRISCV64Frame", "ConnFreeX86_64Equal", "ConnNewARM64Issue", "ConnNewARM64Reads",
     "HeapAllocRISCV64Equal", "IdxDelX86_64Move", "StreamResetRISCV64Frame",),
    ("ConnFreeRISCV64Counter", "ConnFreeRISCV64Finish", "ConnFreeRISCV64Flag", "ConnFreeRISCV64Setup",
     "ConnNewARM64Receive", "IdxDelX86_64Sides", "StreamResetRISCV64Setup",),
    ("ConnFreeRISCV64Transfer", "ConnNewARM64Publish", "IdxDelX86_64Choose",
     "StreamResetRISCV64Transfer",),
    ("ConnFreeRISCV64Nested", "ConnNewARM64Verify", "IdxDelX86_64Traverse", "StreamResetRISCV64Test",),
    ("ConnFreeRISCV64Call", "ConnNewARM64Bound", "IdxDelX86_64Verify", "StreamResetRISCV64Enter",
     "StreamResetRISCV64Finish",),
    ("ConnFreeRISCV64Equal", "ConnNewARM64Equal", "IdxDelX86_64Equal", "StreamResetRISCV64Nested",
     "StreamResetRISCV64Trailer",),
    ("StreamQueueX86_64Memory", "StreamResetRISCV64Call", "StreamResetRISCV64Exit",),
    ("StreamQueueX86_64Start", "StreamResetRISCV64Equal",),
    ("ConnNewRISCV64Frame", "StreamQueueX86_64Alloc",),
    ("ConnNewRISCV64Control", "ConnNewRISCV64Stack", "StreamQueueX86_64Saved",),
    ("ConnNewRISCV64Restore", "ConnNewRISCV64Transfer", "StreamQueueX86_64Check",),
    ("ConnNewRISCV64Branch", "StreamQueueX86_64Prepare",),
    ("ConnNewRISCV64Prefix", "StreamQueueX86_64Commit",),
    ("ConnNewRISCV64Changes", "ConnNewRISCV64Start", "StreamQueueX86_64Copy",),
    ("ConnNewRISCV64Lookup", "ConnNewRISCV64Reads", "StreamQueueX86_64Loop",),
    ("ConnNewRISCV64Flags", "ConnNewRISCV64Install", "ConnNewRISCV64Issue", "ConnNewRISCV64Publish",
     "ConnNewRISCV64Receive", "ConnNewRISCV64Release", "StreamQueueX86_64Success",),
    ("ConnNewRISCV64Finish", "StreamQueueX86_64Finish",),
    ("ConnNewRISCV64Conclude", "StreamQueueX86_64Equal",),
    ("ConnNewRISCV64Bound", "ConnNewX86_64Memory",),
    ("ConnNewRISCV64Equal", "ConnNewX86_64Frame",),
    ("ConnNewX86_64Start",),
    ("ConnNewX86_64Reads", "ConnNewX86_64Return",),
    ("ConnNewX86_64Select",),
    ("ConnNewX86_64Issue", "ConnNewX86_64Receive",),
    ("ConnNewX86_64Publish",),
    ("ConnNewX86_64Verify",),
    ("ConnNewX86_64Bound",),
    ("ConnNewX86_64Equal",),
)
EXPECTED = (
    ("Models/AllocSlotRISCV64", "Models/HandleX86_64", "Models/IdxFindRISCV64",
     "Models/MplexHeaderX86_64", "Models/MsPutRISCV64", "Models/MuxRstRISCV64",
     "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64", "Models/PeerReleaseRISCV64",
     "Models/QStreamOfRISCV64", "Models/RISCV64FFlags", "Models/TopicTidyRISCV64",
     "Models/VarintPutARM64", "Proofs/HandleReference", "Reference/AllocSlot", "Reference/AppStream",
     "Reference/Hash", "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd",
     "Reference/KeepOutbound", "Reference/McArgs", "Reference/McSent", "Reference/MplexHeader",
     "Reference/MsPut", "Reference/MuxRst", "Reference/PeerOther", "Reference/PeerRelease",
     "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellEvent", "Reference/ShellLayout",
     "Reference/TopicTidy",),
    ("Models/AllocSlotARM64", "Models/AllocSlotRISCV64Contract", "Models/AllocSlotX86_64",
     "Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/McSentX86_64",
     "Models/MplexHeaderARM64", "Models/MsPutX86_64", "Models/MuxRstRISCV64RAM",
     "Models/PeerOtherX86_64", "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64",
     "Proofs/HandleX86_64Steps", "Proofs/TopicTidyRISCV64Decode", "Reference/ActionReserve",
     "Reference/ConnFree", "Reference/GSAlloc", "Reference/HeapAlloc", "Reference/IdxFind",
     "Reference/OnStreamClose", "Reference/PeerEvict", "Reference/QStreamOf",
     "Reference/StreamRemoteFin", "Reference/StreamReset", "Reference/TopicFind",
     "Requirements/HeapFree", "Requirements/IdLessRISCV64",),
    ("Models/AllocSlotARM64Contract", "Models/AllocSlotRISCV64Schedule",
     "Models/AllocSlotX86_64Contract", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64",
     "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/TopicFindX86_64", "Proofs/TopicTidyRISCV64Steps",
     "Reference/ConnNew", "Reference/IdxDel", "Reference/QFin", "Reference/SeenFind",
     "Reference/StreamQueue", "Requirements/ConnFree", "Requirements/GSAlloc",
     "Requirements/HeapAlloc", "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstRISCV64",
     "Requirements/QStreamOfRISCV64", "Requirements/StreamRemoteFin", "Requirements/StreamReset",),
    ("Models/ConnFreeRISCV64", "Models/ConnNewARM64", "Models/ConnNewRISCV64", "Models/ConnNewX86_64",
     "Models/HeapAllocRISCV64", "Models/HeapFreeRISCV64", "Models/HeapFreeX86_64",
     "Models/IdxDelX86_64", "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract",
     "Models/MsPutRISCV64Schedule", "Models/MuxRstRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/PeerReleaseRISCV64Schedule", "Models/QFinNotifyRISCV64",
     "Models/QFinRISCV64", "Models/QStreamOfRISCV64Schedule", "Models/StreamResetRISCV64",
     "Models/TopicFindX86_64Contract", "Reference/OnDial", "Reference/PBVarint",
     "Requirements/AllocSlotARM64Equal", "Requirements/AllocSlotRISCV64Equal",
     "Requirements/AllocSlotX86_64Equal", "Requirements/ConnNew", "Requirements/IdxDel",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/QFinNotify", "Requirements/StreamQueue",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/OnDialARM64", "Models/OnDialRISCV64",
     "Models/OnDialX86_64", "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/TopicGetScanX86_64", "Reference/PBHead", "Requirements/IdxFindX86_64Equal",
     "Requirements/MsPutRISCV64Equal", "Requirements/OnDial", "Requirements/OnStreamCloseARM64Equal",
     "Requirements/OnStreamCloseRISCV64Equal", "Requirements/OnStreamCloseX86_64Equal",
     "Requirements/QFin",),
    ("Models/ConnFreeARM64", "Models/ConnFreeX86_64", "Models/GSAllocX86_64", "Models/HeapAllocARM64",
     "Models/HeapAllocX86_64", "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path",
     "Models/StreamQueueX86_64", "Models/StreamResetARM64", "Models/StreamResetX86_64",
     "Models/TopicGetScanX86_64Contract", "Reference/PBBytes", "Requirements/HeapFreeX86_64Equal",),
    ("Models/ConnFreeARM64Contract", "Models/ConnFreeRISCV64Contract",
     "Models/ConnFreeX86_64Contract", "Models/HeapAllocRISCV64Contract", "Models/PBBytesX86_64",
     "Models/QFinNotifyRISCV64Contract", "Models/StreamResetARM64Contract",
     "Models/StreamResetRISCV64Contract", "Models/StreamResetX86_64Contract",
     "Requirements/HeapFreeARM64Equal", "Requirements/HeapFreeRISCV64Equal", "Requirements/PBBytes",),
    ("Models/GSAllocX86_64Contract", "Models/HeapAllocARM64Contract",
     "Models/HeapAllocX86_64Contract", "Models/IdxDelX86_64Contract", "Models/PBBytesX86_64Contract",
     "Models/QFinRISCV64Contract", "Requirements/ConnFreeARM64Equal",
     "Requirements/ConnFreeRISCV64Equal", "Requirements/ConnFreeX86_64Equal",
     "Requirements/HeapAllocRISCV64Equal", "Requirements/StreamResetRISCV64Equal",),
    ("Models/ConnNewRISCV64Contract", "Models/IdxDelX86_64Schedule",
     "Requirements/GSAllocX86_64Equal", "Requirements/HeapAllocARM64Equal",
     "Requirements/HeapAllocX86_64Equal", "Requirements/PBBytesX86_64Equal",),
    ("Models/ConnNewARM64Contract", "Models/ConnNewX86_64Contract",
     "Models/StreamQueueX86_64Contract", "Requirements/ConnNewRISCV64Equal",
     "Requirements/IdxDelX86_64Equal",),
    ("Models/OnDialRISCV64Contract", "Models/StreamQueueX86_64Schedule",
     "Requirements/ConnNewARM64Equal", "Requirements/ConnNewX86_64Equal",),
    ("Models/OnDialARM64Segments", "Models/OnDialX86_64Segments", "Requirements/OnDialRISCV64Equal",
     "Requirements/StreamQueueX86_64Equal",),
    ("Models/OnDialARM64Contract", "Models/OnDialX86_64Contract",),
    ("Requirements/OnDialARM64Equal", "Requirements/OnDialX86_64Equal",),
)
SUBMISSION = (
    ("OnDialARM64Steps", "OnDialARM64Timing", "OnDialRISCV64Decode", "OnDialRISCV64Timing",
     "OnDialReference", "OnDialX86_64Effects", "OnDialX86_64Timing",),
    ("OnDialARM64Segments", "OnDialAllocated", "OnDialRISCV64Fetch", "OnDialX86_64Step0",
     "OnDialX86_64Step13", "OnDialX86_64Step25", "OnDialX86_64Step38", "OnDialX86_64Step49",
     "OnDialX86_64Step52", "OnDialX86_64Step62", "OnDialX86_64Step70", "OnDialX86_64Step82",),
    ("OnDialARM64View", "OnDialRISCV64Boundary", "OnDialRISCV64View", "OnDialX86_64Steps",
     "OnDialX86_64View",),
    ("OnDialARM64Memory", "OnDialRISCV64Memory", "OnDialX86_64Segments",),
    ("OnDialARM64Return", "OnDialARM64Start", "OnDialRISCV64Ops", "OnDialX86_64Memory",),
    ("OnDialARM64Allocate", "OnDialRISCV64Recorded", "OnDialX86_64Start",),
    ("OnDialARM64Initial", "OnDialRISCV64Delta", "OnDialX86_64Allocate", "OnDialX86_64Return",),
    ("OnDialARM64Resume", "OnDialRISCV64Frame", "OnDialX86_64Initial",),
    ("OnDialARM64Small", "OnDialRISCV64Control", "OnDialRISCV64Stack", "OnDialX86_64Resume",),
    ("OnDialARM64Action", "OnDialRISCV64Prefix", "OnDialRISCV64Restore", "OnDialRISCV64Transfer",
     "OnDialX86_64Small",),
    ("OnDialARM64DialFailed", "OnDialARM64Row", "OnDialARM64Undo", "OnDialRISCV64Branch",
     "OnDialX86_64Action",),
    ("OnDialARM64Copy", "OnDialARM64Free", "OnDialRISCV64Start", "OnDialX86_64DialFailed",
     "OnDialX86_64Row", "OnDialX86_64Undo",),
    ("OnDialARM64Compute", "OnDialARM64Factor", "OnDialARM64Locate", "OnDialARM64Loop",
     "OnDialRISCV64Allocate", "OnDialRISCV64Small", "OnDialX86_64Copy", "OnDialX86_64Free",),
    ("OnDialARM64Post", "OnDialRISCV64Resume", "OnDialX86_64Loop",),
    ("OnDialARM64TCP", "OnDialRISCV64Action", "OnDialRISCV64Row", "OnDialX86_64Post",),
    ("OnDialARM64Publish", "OnDialRISCV64DialAction", "OnDialRISCV64DialFailed",
     "OnDialRISCV64Fields", "OnDialRISCV64Undo", "OnDialX86_64TCP",),
    ("OnDialARM64DialAction", "OnDialRISCV64Byte", "OnDialRISCV64Compute", "OnDialRISCV64Copy",
     "OnDialRISCV64Factor", "OnDialRISCV64Pending", "OnDialRISCV64TCP", "OnDialX86_64DialAction",),
    ("OnDialARM64Complete", "OnDialRISCV64Loop", "OnDialX86_64Complete",),
    ("OnDialARM64Bound", "OnDialRISCV64Mode", "OnDialX86_64Bound",),
    ("OnDialARM64Equal", "OnDialRISCV64Complete", "OnDialX86_64Equal",),
    ("OnDialRISCV64Bound",),
    ("OnDialRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.OnDial" then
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
    if len(prior) != 5710:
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
        filename = f"OnDial{isa}Equal"
        prefix = f"Libp2p.OnDial.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="on-dial-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
