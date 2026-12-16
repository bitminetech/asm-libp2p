#!/usr/bin/env python3
"""Check the stream write Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/on-stream-write")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "e04b4f3b28087de09bc5d902a18c58ad15abc8a4"
PRIOR_CANDIDATE = "f14e7470ec71047c6de63dc8222b3dde3e47f406"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("AppStreamARM64Frame", "AppStreamPublic", "AppStreamRISCV64Decode", "AppStreamX86_64Steps",
     "BehaviourPenaltyRISCV64Decode", "GSAllocARM64Steps", "GSAllocRISCV64Decode", "GSAllocReference",
     "HeapFreeARM64Steps", "HeapFreeMetadata", "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique",
     "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxAddRISCV64Decode",
     "IdxAddRISCV64Interleavings", "IdxAddReduction", "IdxDelRISCV64Decode", "IdxFindLayout",
     "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode", "MsPutRISCV64Decode",
     "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps", "MuxRstARM64Steps",
     "MuxRstRISCV64Decode", "MuxRstRISCV64Interleavings", "MuxRstRISCV64RAM",
     "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference",
     "OnStreamCloseX86_64Steps", "PeerConnsRISCV64Decode", "PeerEvictARM64Steps",
     "PeerEvictReference", "PeerEvictX86_64Steps", "PeerOtherX86_64Steps", "PeerReleaseReference",
     "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QFinRISCV64Decode",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "SeenDropTailRISCV64Decode", "ShellLayoutRISCV64Decode", "ShellLayoutReference",
     "StreamAbortRISCV64Decode", "StreamQueueARM64Steps", "StreamQueueRISCV64Decode",
     "StreamRemoteFinReference", "StreamResetARM64Steps", "StreamResetRISCV64Decode",
     "StreamResetX86_64Steps",),
    ("AppStreamARM64Call", "AppStreamARM64Effects", "AppStreamARM64Setup", "AppStreamRISCV64Fetch",
     "AppStreamX86_64Locality", "AppStreamX86_64Setup", "BehaviourPenaltyRISCV64Fetch",
     "GSAllocARM64Segments", "GSAllocRISCV64Fetch", "GSAllocRISCV64Unique", "GSAllocX86_64Effects",
     "HeapFreeARM64Segments", "HeapFreeFields", "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch",
     "IdxAddARM64Frame", "IdxAddRISCV64Fetch", "IdxAddRISCV64Steps", "IdxDelRISCV64Fetch",
     "IdxDelRISCV64Unique", "IdxDelReference", "IdxDelX86_64Effects", "IdxFindBounds",
     "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "McSentX86_64Steps", "MsPutRISCV64Fetch",
     "MsPutRISCV64Steps", "MuxRstARM64", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch",
     "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps",
     "PeerEvictARM64Segments", "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QFinRISCV64Fetch",
     "QStreamOfRISCV64Fetch", "SeenDropTailRISCV64Fetch", "SeenFindReference",
     "ShellLayoutARM64Steps", "ShellLayoutRISCV64Steps", "StreamAbortRISCV64Fetch",
     "StreamAbortX86_64Steps", "StreamQueueARM64Segments", "StreamQueueRISCV64Fetch",
     "StreamQueueX86_64Effects", "StreamResetARM64Segments", "StreamResetRISCV64Fetch",
     "StreamResetRISCV64Unique", "StreamResetX86_64Segments",),
    ("AppStreamARM64Memory", "AppStreamARM64Public", "AppStreamRISCV64Boundary",
     "AppStreamX86_64Call", "AppStreamX86_64Schedule", "BehaviourPenaltyRISCV64Retire",
     "GSAllocX86_64Part0", "GSAllocX86_64Part1", "GSAllocX86_64Part2", "HeapFreeWords",
     "HeapFreeX86_64Effect", "IdLessRISCV64Boundary", "IdxAddRISCV64RAM", "IdxDelBounds",
     "IdxDelX86_64Part0", "IdxDelX86_64Part1", "IdxDelX86_64Part2", "IdxFindAccess",
     "IdxFindRISCV64RAM", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "ListOutboundRISCV64Steps",
     "MsPutRISCV64RAM", "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps",
     "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready", "PeerConnsRISCV64RAM",
     "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "StreamAbortX86_64Segments",
     "StreamQueueRISCV64Unique", "StreamQueueX86_64Steps",),
    ("AppStreamARM64Resume", "AppStreamRISCV64Locality", "AppStreamX86_64Memory",
     "GSAllocRISCV64Boundary", "GSAllocWords", "GSAllocX86_64Steps", "HeapFreeRISCV64Boundary",
     "HeapFreeX86_64Steps0", "HeapFreeX86_64Steps1", "HeapFreeX86_64Steps2", "IdLessRISCV64Support",
     "IdxAddRISCV64Boundary", "IdxDelARM64Length", "IdxDelARM64Steps", "IdxDelRISCV64Boundary",
     "IdxDelRISCV64Length", "IdxDelX86_64Length", "IdxDelX86_64Steps", "IdxFindRISCV64Boundary",
     "IdxFindX86_64Bytes", "MsPutRISCV64Boundary", "MuxRstRISCV64Support", "OnStreamCloseARM64Frame",
     "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QFinRISCV64Boundary", "QStreamOfRISCV64Support",
     "SeenDropTailReference", "SeenFindTransport", "StreamAbortARM64Steps",
     "StreamAbortRISCV64Boundary", "StreamQueueX86_64Segments", "StreamResetFields",
     "StreamResetRISCV64Boundary",),
    ("AppStreamARM64Filter", "AppStreamRISCV64Setup", "AppStreamX86_64Public",
     "AppStreamX86_64Resume", "GSAllocRISCV64Safe", "GSAllocX86_64Segments", "HeapFreeX86_64Steps",
     "IdxAddRISCV64Locality", "IdxDelARM64Segments", "IdxDelX86_64Segments", "IdxFindRISCV64Locality",
     "IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary", "MsPutRISCV64Locality",
     "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop",
     "SeenDropTailRISCV64Boundary", "SeenDropTailTransport", "StreamAbortARM64Segments",
     "StreamAbortReference", "StreamQueueRISCV64Boundary", "StreamQueueReference", "StreamResetView",),
    ("AppStreamARM64Finish", "AppStreamRISCV64Invoke", "AppStreamX86_64Filter",
     "HeapFreeX86_64Segments", "IdxAddRISCV64Path", "IdxFindRISCV64Path", "IdxFindX86_64Call",
     "KeepOutboundRISCV64Scalar", "MsPutRISCV64Path", "OnStreamCloseRISCV64Path",
     "PeerReleaseARM64Call", "StreamQueueInputs", "StreamResetTrailer",),
    ("AppStreamARM64Concurrency", "AppStreamARM64Execution", "AppStreamRISCV64Call",
     "AppStreamX86_64Path", "IdxAddRISCV64Scalar", "IdxFindRISCV64Observations",
     "IdxFindRISCV64Scalar", "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps",
     "MsPutRISCV64Observations", "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations",
     "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal",),
    ("AppStreamARM64Serial", "AppStreamRISCV64Resume", "AppStreamX86_64Finish", "IdxFindRISCV64Ops",
     "KeepOutboundRISCV64Access", "MsPutRISCV64Branches", "MsPutRISCV64Ops",
     "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",),
    ("AppStreamARM64Properties", "AppStreamX86_64Footprint", "GSAllocARM64Memory",
     "GSAllocRISCV64Memory", "HeapFreeARM64Memory", "HeapFreeRISCV64Memory", "IdxDelARM64Memory",
     "IdxDelRISCV64Memory", "IdxDelX86_64Memory", "KeepOutboundRISCV64Memory", "MsPutRISCV64Store",
     "OnStreamCloseRISCV64Return", "PeerEvictARM64Setup", "PeerEvictX86_64Setup", "QFinRISCV64Ops",
     "SeenDropTailRISCV64Memory", "StreamAbortRISCV64Memory", "StreamQueueRISCV64Memory",
     "StreamResetRISCV64Memory",),
    ("AppStreamARM64Equal", "AppStreamX86_64Equal", "GSAllocARM64Back", "GSAllocARM64Safe",
     "GSAllocRISCV64Ops", "GSAllocX86_64Memory", "HeapFreeARM64ABI", "HeapFreeARM64Entry",
     "HeapFreeARM64Flags", "HeapFreeARM64Probe", "HeapFreeARM64Top", "HeapFreeRISCV64Ops",
     "HeapFreeX86_64Memory", "IdxDelARM64Frame", "IdxDelRISCV64Ops", "IdxDelX86_64Frame",
     "KeepOutboundRISCV64BranchOps", "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops",
     "PeerEvictARM64Visit", "PeerEvictX86_64Visit", "SeenDropTailRISCV64Ops", "StreamAbortRISCV64Ops",
     "StreamQueueRISCV64Ops", "StreamResetRISCV64Ops",),
    ("AppStreamRISCV64Control", "GSAllocARM64Advance", "GSAllocARM64Exhausted", "GSAllocARM64Finish",
     "GSAllocARM64Grow", "GSAllocARM64Init", "GSAllocARM64Ready", "GSAllocARM64Split",
     "GSAllocARM64Start", "GSAllocARM64Take", "GSAllocARM64TakeNext", "GSAllocARM64Toolarge",
     "GSAllocRISCV64Recorded", "GSAllocX86_64Back", "GSAllocX86_64Safe", "HeapFreeARM64Detach00",
     "HeapFreeARM64Detach01", "HeapFreeARM64Detach10", "HeapFreeARM64Detach11",
     "HeapFreeARM64Insert0", "HeapFreeARM64Insert1", "HeapFreeARM64Setup", "HeapFreeRISCV64Recorded",
     "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1", "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1",
     "HeapFreeX86_64Leave", "HeapFreeX86_64Parts", "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1",
     "HeapFreeX86_64Setup", "HeapFreeX86_64Top0", "HeapFreeX86_64Top1", "IdxDelARM64Init",
     "IdxDelARM64Rounds", "IdxDelRISCV64Recorded", "IdxDelX86_64Init", "IdxDelX86_64Rounds",
     "MsPutRISCV64Loop", "SeenDropTailRISCV64Recorded", "StreamAbortRISCV64Recorded",
     "StreamQueueRISCV64Recorded", "StreamResetRISCV64Recorded",),
    ("AppStreamRISCV64Scalar", "GSAllocARM64Equal", "GSAllocRISCV64Branch", "GSAllocX86_64Advance",
     "GSAllocX86_64Exhausted", "GSAllocX86_64Finish", "GSAllocX86_64Grow", "GSAllocX86_64Init",
     "GSAllocX86_64Ready", "GSAllocX86_64Split", "GSAllocX86_64Start", "GSAllocX86_64Take",
     "GSAllocX86_64TakeNext", "GSAllocX86_64Toolarge", "HeapFreeARM64Walk", "HeapFreeRISCV64Branch",
     "HeapFreeRISCV64Scalar", "HeapFreeX86_64Detach00", "HeapFreeX86_64Detach01",
     "HeapFreeX86_64Detach10", "HeapFreeX86_64Detach11", "HeapFreeX86_64Promote", "IdxDelARM64Bytes",
     "IdxDelRISCV64Branch", "IdxDelX86_64Bytes", "MsPutRISCV64Setup", "SeenDropTailRISCV64Branch",
     "StreamAbortRISCV64Delta", "StreamQueueRISCV64Branch", "StreamResetRISCV64Branch",),
    ("AppStreamRISCV64Fields", "GSAllocX86_64Equal", "HeapFreeARM64Equal", "HeapFreeRISCV64Loop",
     "HeapFreeX86_64Walk", "IdxDelARM64Hash", "IdxDelRISCV64Loads", "IdxDelX86_64Hash",
     "MsPutRISCV64Call", "StreamQueueRISCV64Control",),
    ("AppStreamRISCV64Epilogue", "AppStreamRISCV64Filter", "AppStreamRISCV64Output",
     "AppStreamRISCV64Properties", "AppStreamRISCV64Schedule", "HeapFreeRISCV64Begin0",
     "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1",
     "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10",
     "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1",
     "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote",
     "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1", "HeapFreeX86_64Equal",
     "IdxDelARM64Start", "IdxDelRISCV64Intact", "IdxDelX86_64Start", "MsPutRISCV64Equal",
     "StreamResetARM64Memory",),
    ("AppStreamRISCV64Execution", "GSAllocRISCV64Ready", "HeapFreeRISCV64Walk", "IdxDelARM64Probe",
     "IdxDelRISCV64Control", "IdxDelX86_64Probe", "StreamResetARM64Setup", "StreamResetX86_64Memory",),
    ("AppStreamRISCV64Equal", "GSAllocRISCV64Control", "HeapFreeRISCV64Finish", "IdxDelARM64Occupied",
     "IdxDelRISCV64Frame", "IdxDelX86_64Occupied", "StreamResetARM64Call", "StreamResetX86_64Setup",),
    ("GSAllocRISCV64Frame", "HeapFreeRISCV64Safety", "IdxDelARM64Finish", "IdxDelRISCV64Bytes",
     "IdxDelRISCV64Init", "IdxDelRISCV64Start", "IdxDelX86_64Finish", "IdxDelX86_64Jumps",
     "StreamResetARM64Restore", "StreamResetX86_64Call",),
    ("GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow",
     "GSAllocRISCV64Init", "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split",
     "GSAllocRISCV64Start", "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "HeapFreeRISCV64Equal",
     "IdxDelARM64Advance", "IdxDelRISCV64Rounds", "IdxDelX86_64Advance", "StreamResetARM64Equal",
     "StreamResetX86_64Resume",),
    ("GSAllocRISCV64Equal", "IdxDelARM64Move", "IdxDelRISCV64Hash", "IdxDelX86_64Move",
     "StreamAbortARM64Memory", "StreamResetRISCV64Frame", "StreamResetX86_64Restore",),
    ("IdxDelARM64Sides", "IdxDelRISCV64Probe", "IdxDelX86_64Sides", "StreamAbortARM64Check",
     "StreamResetRISCV64Setup", "StreamResetX86_64Equal",),
    ("IdxDelARM64Choose", "IdxDelRISCV64Advance", "IdxDelRISCV64Move", "IdxDelRISCV64Occupied",
     "IdxDelX86_64Choose", "StreamAbortARM64Failed", "StreamAbortARM64Full", "StreamAbortARM64Hidden",
     "StreamAbortARM64Other", "StreamAbortARM64Protocol", "StreamAbortARM64Remote",
     "StreamAbortARM64Reset", "StreamAbortARM64Short", "StreamAbortX86_64Memory",
     "StreamResetRISCV64Transfer",),
    ("IdxDelARM64Traverse", "IdxDelRISCV64Sides", "IdxDelX86_64Traverse", "StreamAbortARM64Pending",
     "StreamAbortX86_64Check", "StreamResetRISCV64Test",),
    ("IdxDelARM64Verify", "IdxDelRISCV64Choose", "IdxDelX86_64Verify", "StreamAbortARM64Verify",
     "StreamAbortX86_64Failed", "StreamAbortX86_64Full", "StreamAbortX86_64Hidden",
     "StreamAbortX86_64Other", "StreamAbortX86_64Protocol", "StreamAbortX86_64Remote",
     "StreamAbortX86_64Reset", "StreamAbortX86_64Short", "StreamResetRISCV64Enter",
     "StreamResetRISCV64Finish",),
    ("IdxDelARM64Equal", "IdxDelRISCV64Traverse", "IdxDelX86_64Equal", "StreamAbortARM64Equal",
     "StreamAbortX86_64Pending", "StreamResetRISCV64Nested", "StreamResetRISCV64Trailer",),
    ("IdxDelRISCV64Verify", "StreamAbortX86_64Verify", "StreamQueueARM64Memory",
     "StreamQueueX86_64Memory", "StreamResetRISCV64Call", "StreamResetRISCV64Exit",),
    ("IdxDelRISCV64Footprint", "IdxDelRISCV64Safe", "StreamAbortX86_64Equal", "StreamQueueARM64Start",
     "StreamQueueX86_64Start", "StreamResetRISCV64Equal",),
    ("IdxDelRISCV64Equal", "StreamAbortRISCV64Frame", "StreamQueueARM64Alloc",
     "StreamQueueX86_64Alloc",),
    ("SeenDropTailRISCV64Start", "StreamAbortRISCV64Control", "StreamQueueARM64Saved",
     "StreamQueueX86_64Saved",),
    ("SeenDropTailRISCV64Enter", "StreamAbortRISCV64Transfer", "StreamQueueARM64Check",
     "StreamQueueX86_64Check",),
    ("StreamAbortRISCV64Start", "StreamQueueARM64Prepare", "StreamQueueRISCV64Frame",
     "StreamQueueX86_64Prepare",),
    ("StreamAbortRISCV64Called", "StreamAbortRISCV64Restore", "StreamQueueARM64Commit",
     "StreamQueueRISCV64Calls", "StreamQueueX86_64Commit",),
    ("StreamAbortRISCV64Conclude", "StreamAbortRISCV64Failed", "StreamAbortRISCV64Full",
     "StreamAbortRISCV64Hidden", "StreamAbortRISCV64Other", "StreamAbortRISCV64Protocol",
     "StreamAbortRISCV64Remote", "StreamAbortRISCV64Reset", "StreamAbortRISCV64Short",
     "StreamQueueARM64Copy", "StreamQueueRISCV64Entry", "StreamQueueRISCV64Start",
     "StreamQueueX86_64Copy",),
    ("StreamAbortRISCV64Equal", "StreamQueueARM64Loop", "StreamQueueRISCV64Alloc",
     "StreamQueueX86_64Loop",),
    ("StreamQueueARM64Success", "StreamQueueRISCV64After", "StreamQueueX86_64Success",),
    ("StreamQueueARM64Finish", "StreamQueueRISCV64Stack", "StreamQueueX86_64Finish",),
    ("StreamQueueARM64Equal", "StreamQueueRISCV64Byte", "StreamQueueRISCV64Check",
     "StreamQueueX86_64Equal",),
    ("StreamQueueRISCV64Inspect",),
    ("StreamQueueRISCV64Attach",),
    ("StreamQueueRISCV64Commit",),
    ("StreamQueueRISCV64Copy",),
    ("StreamQueueRISCV64Loop",),
    ("StreamQueueRISCV64Success",),
    ("StreamQueueRISCV64Finish",),
    ("StreamQueueRISCV64Equal",),
)
EXPECTED = (
    ("Models/HandleARM64", "Models/HandleX86_64", "Models/IdxAddRISCV64", "Models/IdxFindRISCV64",
     "Models/MplexHeaderX86_64", "Models/MsPutRISCV64", "Models/MuxRstRISCV64",
     "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64", "Models/PeerReleaseRISCV64",
     "Models/QStreamOfRISCV64", "Models/RISCV64FFlags", "Models/StreamRISCV64",
     "Models/TopicTidyRISCV64", "Models/VarintPutARM64", "Proofs/HandleRISCV64Boundary",
     "Proofs/HandleRISCV64Interleavings", "Proofs/HandleReference", "Proofs/SlotARM64",
     "Reference/AppStream", "Reference/Hash", "Reference/HeapFree", "Reference/IdLess",
     "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs", "Reference/McSent",
     "Reference/MplexHeader", "Reference/MsPut", "Reference/MuxRst", "Reference/PeerOther",
     "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs",
     "Reference/ShellConnEvent", "Reference/ShellEvent", "Reference/ShellLayout",
     "Reference/TopicTidy", "Requirements/SlotARM64Equal", "Requirements/SlotRISCV64",
     "Requirements/SlotX86_64",),
    ("Models/AppStreamRISCV64", "Models/BehaviourPenaltyRISCV64", "Models/ConnHandleX86_64",
     "Models/IdxAddARM64", "Models/McSentX86_64", "Models/MplexHeaderARM64", "Models/MsPutX86_64",
     "Models/MuxRstARM64", "Models/MuxRstRISCV64RAM", "Models/PeerOtherX86_64",
     "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64", "Models/SlotRISCV64Schedule",
     "Models/StreamX86_64", "Proofs/ConnHandleReference", "Proofs/MplexHeader",
     "Proofs/SlotARM64Concurrency", "Proofs/SlotRISCV64Boundary", "Proofs/SlotX86_64",
     "Proofs/StreamRISCV64Decode", "Proofs/TopicTidyRISCV64Decode", "Reference/GSAlloc",
     "Reference/IdxFind", "Reference/OnStreamClose", "Reference/PeerEvict", "Reference/QStreamOf",
     "Reference/SeenTail", "Reference/StreamFailed", "Reference/StreamRemoteFin",
     "Reference/StreamReset", "Reference/TopicFind", "Requirements/HandleARM64",
     "Requirements/HandleX86_64", "Requirements/HeapFree", "Requirements/IdLessRISCV64",
     "Requirements/SlotX86_64Equal", "Requirements/StreamRISCV64",),
    ("Models/AppStreamX86_64", "Models/ConnHandleARM64", "Models/HeapFreeARM64",
     "Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract", "Models/IdxAddRISCV64Contract",
     "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64", "Models/MsPutRISCV64Contract",
     "Models/OnStreamCloseARM64", "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64",
     "Models/PBVarint", "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/StreamARM64", "Models/TopicFindX86_64",
     "Proofs/HandleARM64Steps", "Proofs/MplexHeaderARM64", "Proofs/MplexHeaderX86_64",
     "Proofs/SlotARM64Equal", "Proofs/SlotRISCV64Interleavings", "Proofs/SlotX86_64Concurrency",
     "Proofs/StreamRISCV64Fetch", "Proofs/TopicTidyRISCV64Steps", "Reference/IdxDel",
     "Reference/QFin", "Reference/SeenFind", "Reference/StreamAbort", "Reference/StreamQueue",
     "Requirements/GSAlloc", "Requirements/HandleARM64Equal", "Requirements/HandleX86_64Equal",
     "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstARM64", "Requirements/MuxRstRISCV64",
     "Requirements/QStreamOfRISCV64", "Requirements/SlotRISCV64Equal", "Requirements/StreamRemoteFin",
     "Requirements/StreamReset", "Requirements/StreamX86_64",),
    ("Models/AppStreamARM64", "Models/GSAllocRISCV64", "Models/HeapFreeRISCV64",
     "Models/HeapFreeX86_64", "Models/IdxAddRISCV64Schedule", "Models/IdxDelARM64",
     "Models/IdxDelRISCV64", "Models/IdxDelX86_64", "Models/IdxFindRISCV64Schedule",
     "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule", "Models/MuxRstRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64", "Models/QFinRISCV64",
     "Models/QStreamOfRISCV64Schedule", "Models/StreamAbortARM64", "Models/StreamAbortRISCV64",
     "Models/StreamAbortX86_64", "Models/StreamQueueRISCV64", "Models/StreamResetRISCV64",
     "Models/TopicFindX86_64Contract", "Proofs/HandleARM64", "Proofs/MplexHeaderX86_64Concurrency",
     "Proofs/SlotRISCV64", "Proofs/SlotX86_64Equal", "Proofs/StreamRISCV64Registers",
     "Reference/OnStreamWrite", "Reference/PBVarint", "Reference/SeenDropTail",
     "Requirements/ConnHandleARM64", "Requirements/ConnHandleX86_64", "Requirements/IdxDel",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/QFinNotify", "Requirements/StreamARM64", "Requirements/StreamAbort",
     "Requirements/StreamQueue", "Requirements/StreamRISCV64Equal", "Requirements/StreamX86_64Equal",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/OnStreamWriteARM64", "Models/OnStreamWriteRISCV64",
     "Models/OnStreamWriteX86_64", "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/SeenDropTailRISCV64", "Models/TopicGetScanX86_64", "Proofs/ConnHandleARM64Steps",
     "Proofs/ConnHandleX86_64Steps", "Proofs/HandleARM64Concurrency", "Proofs/SlotRISCV64Equal",
     "Proofs/StreamARM64Prefix", "Proofs/StreamRISCV64Boundary", "Reference/PBHead",
     "Requirements/AppStreamRISCV64", "Requirements/AppStreamX86_64",
     "Requirements/IdxFindX86_64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/OnStreamWrite", "Requirements/QFin",
     "Requirements/SeenDropTail", "Requirements/StreamARM64Equal",),
    ("Models/GSAllocARM64", "Models/GSAllocX86_64", "Models/HeapFreeARM64Path",
     "Models/HeapFreeRISCV64Path", "Models/StreamQueueARM64", "Models/StreamQueueX86_64",
     "Models/StreamResetARM64", "Models/StreamResetX86_64", "Models/TopicGetScanX86_64Contract",
     "Proofs/HandleARM64Equal", "Proofs/StreamARM64Setup", "Proofs/StreamRISCV64Memory",
     "Proofs/StreamX86_64Steps", "Reference/PBBytes", "Requirements/AppStreamARM64",
     "Requirements/AppStreamRISCV64Equal", "Requirements/AppStreamX86_64Equal",
     "Requirements/HeapFreeX86_64Equal",),
    ("Models/GSAllocRISCV64Contract", "Models/IdxDelRISCV64Contract", "Models/PBBytesARM64",
     "Models/PBBytesX86_64", "Models/QFinNotifyRISCV64Contract", "Models/StreamResetARM64Contract",
     "Models/StreamResetRISCV64Contract", "Models/StreamResetX86_64Contract",
     "Proofs/StreamARM64Call", "Proofs/StreamRISCV64Locality", "Proofs/StreamX86_64Memory",
     "Requirements/AppStreamARM64Equal", "Requirements/HeapFreeARM64Equal",
     "Requirements/HeapFreeRISCV64Equal", "Requirements/PBBytes",),
    ("Models/GSAllocARM64Contract", "Models/GSAllocX86_64Contract", "Models/IdxDelARM64Contract",
     "Models/IdxDelRISCV64Schedule", "Models/IdxDelX86_64Contract", "Models/PBBytesARM64Contract",
     "Models/PBBytesX86_64Contract", "Models/QFinRISCV64Contract", "Proofs/StreamARM64Return",
     "Proofs/StreamRISCV64Setup", "Proofs/StreamX86_64Setup", "Requirements/GSAllocRISCV64Equal",
     "Requirements/StreamResetARM64Equal", "Requirements/StreamResetRISCV64Equal",
     "Requirements/StreamResetX86_64Equal",),
    ("Models/IdxDelARM64Schedule", "Models/IdxDelX86_64Schedule",
     "Models/SeenDropTailRISCV64Contract", "Models/StreamAbortARM64Contract",
     "Models/StreamAbortRISCV64Contract", "Models/StreamAbortX86_64Contract",
     "Models/StreamQueueRISCV64Contract", "Proofs/StreamARM64Concurrency", "Proofs/StreamRISCV64Call",
     "Proofs/StreamX86_64Call", "Requirements/GSAllocARM64Equal", "Requirements/GSAllocX86_64Equal",
     "Requirements/IdxDelRISCV64Equal", "Requirements/PBBytesARM64Equal",
     "Requirements/PBBytesX86_64Equal",),
    ("Models/StreamQueueARM64Contract", "Models/StreamQueueRISCV64Schedule",
     "Models/StreamQueueX86_64Contract", "Proofs/StreamARM64Properties",
     "Proofs/StreamRISCV64Execution", "Proofs/StreamX86_64Execution", "Requirements/IdxDelARM64Equal",
     "Requirements/IdxDelX86_64Equal", "Requirements/SeenDropTailRISCV64Equal",
     "Requirements/StreamAbortARM64Equal", "Requirements/StreamAbortRISCV64Equal",
     "Requirements/StreamAbortX86_64Equal",),
    ("Models/StreamQueueARM64Schedule", "Models/StreamQueueX86_64Schedule", "Proofs/StreamARM64Equal",
     "Proofs/StreamRISCV64Schedule", "Proofs/StreamX86_64Locality",
     "Requirements/StreamQueueRISCV64Equal",),
    ("Models/OnStreamWriteRISCV64Contract", "Proofs/StreamRISCV64Equal",
     "Proofs/StreamX86_64Schedule", "Requirements/StreamQueueARM64Equal",
     "Requirements/StreamQueueX86_64Equal",),
    ("Models/OnStreamWriteARM64Contract", "Models/OnStreamWriteX86_64Contract",
     "Proofs/StreamX86_64Properties", "Requirements/OnStreamWriteRISCV64Equal",),
    ("Proofs/StreamX86_64Effects", "Requirements/OnStreamWriteARM64Equal",
     "Requirements/OnStreamWriteX86_64Equal",),
    ("Proofs/StreamX86_64Equal",),
)
SUBMISSION = (
    ("OnStreamWriteARM64Steps", "OnStreamWriteRISCV64Decode", "OnStreamWriteReference",
     "OnStreamWriteX86_64Steps",),
    ("OnStreamWriteARM64Segments", "OnStreamWriteRISCV64Fetch", "OnStreamWriteX86_64Segments",),
    ("OnStreamWriteARM64Memory", "OnStreamWriteRISCV64Boundary", "OnStreamWriteX86_64Memory",),
    ("OnStreamWriteARM64Lookup", "OnStreamWriteRISCV64Memory", "OnStreamWriteX86_64Lookup",),
    ("OnStreamWriteARM64Start", "OnStreamWriteRISCV64Ops", "OnStreamWriteX86_64Start",),
    ("OnStreamWriteARM64Select", "OnStreamWriteRISCV64Recorded", "OnStreamWriteX86_64Select",),
    ("OnStreamWriteARM64Active", "OnStreamWriteARM64CalleeMemory", "OnStreamWriteARM64Closed",
     "OnStreamWriteARM64Missing", "OnStreamWriteARM64Return", "OnStreamWriteRISCV64Delta",
     "OnStreamWriteX86_64Active", "OnStreamWriteX86_64Closed", "OnStreamWriteX86_64IssueAbort",
     "OnStreamWriteX86_64IssueQueue", "OnStreamWriteX86_64Missing", "OnStreamWriteX86_64Nested",
     "OnStreamWriteX86_64Return",),
    ("OnStreamWriteARM64IssueAbort", "OnStreamWriteARM64IssueQueue", "OnStreamWriteARM64Nested",
     "OnStreamWriteRISCV64Frame", "OnStreamWriteX86_64CalleeMemory",),
    ("OnStreamWriteARM64Enqueue", "OnStreamWriteRISCV64Control", "OnStreamWriteX86_64Enqueue",),
    ("OnStreamWriteARM64Verify", "OnStreamWriteRISCV64Transfer", "OnStreamWriteX86_64Verify",),
    ("OnStreamWriteARM64Bound", "OnStreamWriteRISCV64Branch", "OnStreamWriteX86_64Bound",),
    ("OnStreamWriteARM64Equal", "OnStreamWriteRISCV64Start", "OnStreamWriteX86_64Equal",),
    ("OnStreamWriteRISCV64Stack",),
    ("OnStreamWriteRISCV64Lookup",),
    ("OnStreamWriteRISCV64Flags", "OnStreamWriteRISCV64Limit", "OnStreamWriteRISCV64Offset",
     "OnStreamWriteRISCV64Restore", "OnStreamWriteRISCV64Result",),
    ("OnStreamWriteRISCV64Abort", "OnStreamWriteRISCV64Queue",),
    ("OnStreamWriteRISCV64Verify",),
    ("OnStreamWriteRISCV64Conclude",),
    ("OnStreamWriteRISCV64Bound",),
    ("OnStreamWriteRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.OnStreamWrite" then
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
    if len(prior) != 5235:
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
        filename = f"OnStreamWrite{isa}Equal"
        prefix = f"Libp2p.OnStreamWrite.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="on-stream-write-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
