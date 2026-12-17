#!/usr/bin/env python3
"""Check the message cache insertion Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/mc-put")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "1b776ed18e9f86c0dad3b0f0ae0811987b59357a"
PRIOR_CANDIDATE = "c730d93ac01bac286a6a5f2117c2a66da3acc156"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "GSAllocReference", "HeapAllocReference", "HeapFreeARM64Steps",
     "HeapFreeMetadata", "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique", "IdLessRISCV64Decode",
     "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxAddRISCV64Decode",
     "IdxAddRISCV64Interleavings", "IdxAddReduction", "IdxAddX86_64Steps", "IdxDelRISCV64Decode",
     "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference",
     "IdxFindX86_64Steps", "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode",
     "McDropTailARM64Steps", "McDropTailRISCV64Decode", "MsPutX86_64Steps", "MuxRstARM64Steps",
     "MuxRstRISCV64Decode", "MuxRstRISCV64Interleavings", "MuxRstRISCV64RAM",
     "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference",
     "OnStreamCloseX86_64Steps", "PeerConnsRISCV64Decode", "PeerEvictARM64Steps",
     "PeerEvictReference", "PeerEvictX86_64Steps", "PeerOtherX86_64Steps", "PeerReleaseReference",
     "PeerReleaseX86_64Steps", "QEventRISCV64Decode", "QEventRISCV64Interleavings",
     "QFinRISCV64Decode", "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "SeenDropTailRISCV64Decode", "ShellLayoutRISCV64Decode", "ShellLayoutReference",
     "StreamResetARM64Steps", "StreamResetRISCV64Decode",),
    ("BehaviourPenaltyRISCV64Fetch", "GSAllocX86_64Effects", "HeapAllocX86_64Effects",
     "HeapFreeARM64Segments", "HeapFreeFields", "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch",
     "IdxAddARM64Frame", "IdxAddARM64Schedule", "IdxAddRISCV64Fetch", "IdxAddRISCV64Steps",
     "IdxAddX86_64Locality", "IdxAddX86_64Segments", "IdxDelRISCV64Fetch", "IdxDelRISCV64Unique",
     "IdxDelReference", "IdxDelX86_64Effects", "IdxFindBounds", "IdxFindRISCV64Fetch",
     "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "McDropTailARM64Segments",
     "McDropTailRISCV64Fetch", "McDropTailRISCV64Unique", "McDropTailX86_64Effects",
     "McSentX86_64Steps", "MuxRstARM64", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch",
     "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps",
     "PeerEvictARM64Segments", "PeerEvictX86_64Segments", "PeerReleaseX86_64Locality",
     "PeerReleaseX86_64Segments", "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch",
     "SeenDropTailRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",
     "ShellLayoutRISCV64Steps", "StreamQueueX86_64Effects", "StreamResetARM64Segments",
     "StreamResetRISCV64Fetch", "StreamResetRISCV64Unique",),
    ("BehaviourPenaltyRISCV64Retire", "GSAllocX86_64Part0", "GSAllocX86_64Part1",
     "GSAllocX86_64Part2", "HeapAllocX86_64Part0", "HeapAllocX86_64Part1", "HeapAllocX86_64Part2",
     "HeapFreeWords", "HeapFreeX86_64Effect", "IdLessRISCV64Boundary", "IdxAddARM64Rounds",
     "IdxAddRISCV64RAM", "IdxAddX86_64Rounds", "IdxAddX86_64Schedule", "IdxDelBounds",
     "IdxDelX86_64Part0", "IdxDelX86_64Part1", "IdxDelX86_64Part2", "IdxFindARM64Steps",
     "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop", "IdxFindX86_64Schedule",
     "ListOutboundRISCV64Steps", "McDropTailX86_64Steps", "MuxRstRISCV64Boundary",
     "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM",
     "OnStreamCloseX86_64Ready", "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps",
     "PeerReleaseX86_64Loop", "PeerReleaseX86_64Schedule", "QEventRISCV64Boundary",
     "QEventRISCV64Steps", "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps",
     "StreamQueueX86_64Steps",),
    ("GSAllocWords", "GSAllocX86_64Steps", "HeapAllocWords", "HeapAllocX86_64Steps",
     "HeapFreeRISCV64Boundary", "HeapFreeX86_64Steps0", "HeapFreeX86_64Steps1",
     "HeapFreeX86_64Steps2", "IdLessRISCV64Support", "IdxAddARM64Loop", "IdxAddRISCV64Boundary",
     "IdxAddX86_64Loop", "IdxAddX86_64Setup", "IdxDelARM64Length", "IdxDelARM64Steps",
     "IdxDelRISCV64Boundary", "IdxDelRISCV64Length", "IdxDelX86_64Length", "IdxDelX86_64Steps",
     "IdxFindARM64Frame", "IdxFindARM64Schedule", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes",
     "McDropTailX86_64Segments", "MuxRstRISCV64Support", "OnStreamCloseARM64Frame",
     "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "PeerReleaseX86_64Call", "QEventRISCV64Support", "QFinRISCV64Boundary",
     "QStreamOfRISCV64Support", "SeenDropTailReference", "SeenFindTransport",
     "StreamQueueX86_64Segments", "StreamResetFields", "StreamResetRISCV64Boundary",),
    ("GSAllocX86_64Segments", "HeapAllocX86_64Segments", "HeapFreeX86_64Steps", "IdxAddARM64Call",
     "IdxAddRISCV64Locality", "IdxAddX86_64Call", "IdxDelARM64Segments", "IdxDelX86_64Segments",
     "IdxFindARM64Loop", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse",
     "KeepOutboundRISCV64Boundary", "McDropTailRISCV64Boundary", "McDropTailReference",
     "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop",
     "PeerReleaseX86_64Equal", "SeenDropTailRISCV64Boundary", "SeenDropTailTransport",
     "StreamQueueReference", "StreamResetView",),
    ("HeapFreeX86_64Segments", "IdxAddARM64Equal", "IdxAddRISCV64Path", "IdxAddX86_64Equal",
     "IdxFindARM64Bytes", "IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar",
     "OnStreamCloseRISCV64Path", "PeerEvictX86_64Unique", "PeerReleaseARM64Call",
     "StreamResetTrailer",),
    ("IdxAddRISCV64Observations", "IdxAddRISCV64Scalar", "IdxFindARM64Traverse",
     "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar", "IdxFindX86_64Equal",
     "KeepOutboundRISCV64Steps", "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar",
     "PeerReleaseARM64Equal",),
    ("IdxAddRISCV64Branches", "IdxAddRISCV64Ops", "IdxAddRISCV64Return", "IdxAddRISCV64Setup",
     "IdxFindARM64Call", "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access",
     "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",),
    ("HeapFreeARM64Memory", "HeapFreeRISCV64Memory", "IdxAddRISCV64Check", "IdxAddRISCV64Rounds",
     "IdxDelARM64Memory", "IdxDelRISCV64Memory", "IdxDelX86_64Memory", "IdxFindARM64Equal",
     "KeepOutboundRISCV64Memory", "McDropTailRISCV64Memory", "OnStreamCloseRISCV64Return",
     "PeerEvictARM64Setup", "PeerEvictX86_64Setup", "QFinRISCV64Ops", "SeenDropTailRISCV64Memory",
     "StreamResetRISCV64Memory",),
    ("GSAllocX86_64Memory", "HeapAllocX86_64Memory", "HeapFreeARM64ABI", "HeapFreeARM64Entry",
     "HeapFreeARM64Flags", "HeapFreeARM64Probe", "HeapFreeARM64Top", "HeapFreeRISCV64Ops",
     "HeapFreeX86_64Memory", "IdxAddRISCV64Loop", "IdxDelARM64Frame", "IdxDelRISCV64Ops",
     "IdxDelX86_64Frame", "KeepOutboundRISCV64BranchOps", "McDropTailRISCV64Ops",
     "OnStreamCloseRISCV64Ops", "PeerEvictARM64Unique", "PeerEvictARM64Visit", "PeerEvictX86_64Visit",
     "SeenDropTailRISCV64Ops", "StreamResetRISCV64Ops",),
    ("GSAllocX86_64Back", "GSAllocX86_64Safe", "HeapFreeARM64Detach00", "HeapFreeARM64Detach01",
     "HeapFreeARM64Detach10", "HeapFreeARM64Detach11", "HeapFreeARM64Insert0", "HeapFreeARM64Insert1",
     "HeapFreeARM64Setup", "HeapFreeRISCV64Recorded", "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1",
     "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1", "HeapFreeX86_64Leave", "HeapFreeX86_64Parts",
     "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1", "HeapFreeX86_64Setup", "HeapFreeX86_64Top0",
     "HeapFreeX86_64Top1", "IdxAddRISCV64Call", "IdxDelARM64Init", "IdxDelARM64Rounds",
     "IdxDelRISCV64Recorded", "IdxDelX86_64Init", "IdxDelX86_64Rounds", "McDropTailRISCV64Recorded",
     "PeerEvictARM64Dispatch", "PeerEvictX86_64Dispatch", "SeenDropTailRISCV64Recorded",
     "StreamResetRISCV64Recorded",),
    ("GSAllocX86_64Advance", "GSAllocX86_64Exhausted", "GSAllocX86_64Finish", "GSAllocX86_64Grow",
     "GSAllocX86_64Init", "GSAllocX86_64Ready", "GSAllocX86_64Split", "GSAllocX86_64Start",
     "GSAllocX86_64Take", "GSAllocX86_64TakeNext", "GSAllocX86_64Toolarge", "HeapFreeARM64Walk",
     "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar", "HeapFreeX86_64Detach00",
     "HeapFreeX86_64Detach01", "HeapFreeX86_64Detach10", "HeapFreeX86_64Detach11",
     "HeapFreeX86_64Promote", "IdxAddRISCV64Equal", "IdxDelARM64Bytes", "IdxDelRISCV64Branch",
     "IdxDelX86_64Bytes", "McDropTailRISCV64Branch", "PeerEvictARM64Call", "PeerEvictX86_64Nested",
     "SeenDropTailRISCV64Branch", "StreamResetRISCV64Branch",),
    ("GSAllocX86_64Equal", "HeapFreeARM64Equal", "HeapFreeRISCV64Loop", "HeapFreeX86_64Walk",
     "IdxDelARM64Hash", "IdxDelRISCV64Loads", "IdxDelX86_64Hash", "McDropTailRISCV64Control",
     "PeerEvictARM64Finish", "PeerEvictX86_64Call",),
    ("HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0",
     "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01",
     "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0",
     "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1",
     "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1",
     "HeapFreeX86_64Equal", "IdxDelARM64Start", "IdxDelRISCV64Intact", "IdxDelX86_64Start",
     "PeerEvictARM64Safety", "PeerEvictX86_64Finish", "StreamResetARM64Memory",),
    ("HeapFreeRISCV64Walk", "IdxDelARM64Probe", "IdxDelRISCV64Control", "IdxDelX86_64Probe",
     "PeerEvictARM64Equal", "PeerEvictX86_64Safety", "StreamResetARM64Setup",),
    ("HeapFreeRISCV64Finish", "IdxDelARM64Occupied", "IdxDelRISCV64Frame", "IdxDelX86_64Occupied",
     "PeerEvictX86_64Equal",),
    ("HeapFreeRISCV64Safety", "IdxDelARM64Finish", "IdxDelRISCV64Bytes", "IdxDelRISCV64Init",
     "IdxDelRISCV64Start", "IdxDelX86_64Finish", "IdxDelX86_64Jumps",),
    ("HeapFreeRISCV64Equal", "IdxDelARM64Advance", "IdxDelRISCV64Rounds", "IdxDelX86_64Advance",),
    ("IdxDelARM64Move", "IdxDelRISCV64Hash", "IdxDelX86_64Move", "StreamResetRISCV64Frame",),
    ("IdxDelARM64Sides", "IdxDelRISCV64Probe", "IdxDelX86_64Sides", "StreamResetRISCV64Setup",),
    ("IdxDelARM64Choose", "IdxDelRISCV64Advance", "IdxDelRISCV64Move", "IdxDelRISCV64Occupied",
     "IdxDelX86_64Choose", "StreamResetRISCV64Transfer",),
    ("IdxDelARM64Traverse", "IdxDelRISCV64Sides", "IdxDelX86_64Traverse", "StreamResetRISCV64Test",),
    ("IdxDelARM64Verify", "IdxDelRISCV64Choose", "IdxDelX86_64Verify", "StreamResetRISCV64Enter",
     "StreamResetRISCV64Finish",),
    ("IdxDelARM64Equal", "IdxDelRISCV64Traverse", "IdxDelX86_64Equal", "StreamResetRISCV64Nested",
     "StreamResetRISCV64Trailer",),
    ("IdxDelRISCV64Verify", "McDropTailARM64Memory", "McDropTailX86_64Memory",
     "StreamQueueX86_64Memory", "StreamResetRISCV64Call", "StreamResetRISCV64Exit",),
    ("IdxDelRISCV64Footprint", "IdxDelRISCV64Safe", "McDropTailARM64Start", "McDropTailX86_64Start",
     "StreamResetRISCV64Equal",),
    ("IdxDelRISCV64Equal", "McDropTailARM64Free", "McDropTailX86_64Free",),
    ("McDropTailARM64Saved", "McDropTailX86_64Del", "SeenDropTailRISCV64Start",),
    ("McDropTailARM64Middle", "McDropTailX86_64Saved", "SeenDropTailRISCV64Enter",),
    ("McDropTailARM64Delete", "McDropTailRISCV64Frame", "McDropTailX86_64Middle",),
    ("McDropTailARM64Finish", "McDropTailRISCV64Calls", "McDropTailX86_64Delete",),
    ("McDropTailARM64Equal", "McDropTailRISCV64Entry", "McDropTailRISCV64Start",
     "McDropTailX86_64Finish",),
    ("McDropTailRISCV64Free", "McDropTailX86_64Equal",),
    ("McDropTailRISCV64Stack",),
    ("McDropTailRISCV64Delete", "McDropTailRISCV64Saved",),
    ("McDropTailRISCV64Clear",),
    ("McDropTailRISCV64Count",),
    ("McDropTailRISCV64Middle",),
    ("McDropTailRISCV64Finish",),
    ("McDropTailRISCV64Equal",),
)
EXPECTED = (
    ("Models/HandleX86_64", "Models/IdxAddRISCV64", "Models/IdxFindRISCV64",
     "Models/MplexHeaderX86_64", "Models/MsPutRISCV64", "Models/MuxRstRISCV64",
     "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64", "Models/PeerReleaseRISCV64",
     "Models/QStreamOfRISCV64", "Models/RISCV64FFlags", "Models/TopicTidyRISCV64",
     "Models/VarintPutARM64", "Reference/AppStream", "Reference/Copy", "Reference/Hash",
     "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd", "Reference/KeepOutbound",
     "Reference/McArgs", "Reference/McSent", "Reference/MplexHeader", "Reference/MsPut",
     "Reference/MuxRst", "Reference/PeerOther", "Reference/PeerRelease", "Reference/QStreamBind",
     "Reference/SeenArgs", "Reference/ShellEvent", "Reference/ShellLayout", "Reference/TopicTidy",),
    ("Models/BehaviourPenaltyRISCV64", "Models/Copy", "Models/IdxAddARM64", "Models/IdxAddX86_64",
     "Models/McSentX86_64", "Models/MplexHeaderARM64", "Models/MsPutX86_64", "Models/MuxRstARM64",
     "Models/MuxRstRISCV64RAM", "Models/PeerOtherX86_64", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Proofs/HandleX86_64Steps", "Proofs/TopicTidyRISCV64Decode",
     "Reference/GSAlloc", "Reference/HeapAlloc", "Reference/IdxFind", "Reference/McTail",
     "Reference/OnStreamClose", "Reference/PeerEvict", "Reference/QStreamOf", "Reference/SeenTail",
     "Reference/StreamRemoteFin", "Reference/StreamReset", "Reference/TopicFind",
     "Requirements/HeapFree", "Requirements/IdLessRISCV64",),
    ("Models/CopyARM64", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxAddRISCV64Contract", "Models/IdxAddX86_64Contract",
     "Models/IdxFindARM64", "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64",
     "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/TopicFindX86_64", "Proofs/Copy",
     "Proofs/TopicTidyRISCV64Steps", "Reference/IdxDel", "Reference/QFin", "Reference/SeenFind",
     "Reference/StreamQueue", "Requirements/GSAlloc", "Requirements/HeapAlloc",
     "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstARM64", "Requirements/MuxRstRISCV64",
     "Requirements/QStreamOfRISCV64", "Requirements/StreamRemoteFin", "Requirements/StreamReset",),
    ("Models/CopyARM64Trace", "Models/HeapFreeRISCV64", "Models/HeapFreeX86_64",
     "Models/IdxAddRISCV64Schedule", "Models/IdxDelARM64", "Models/IdxDelRISCV64",
     "Models/IdxDelX86_64", "Models/IdxFindARM64Contract", "Models/IdxFindRISCV64Schedule",
     "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule", "Models/MuxRstRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64", "Models/QFinRISCV64",
     "Models/QStreamOfRISCV64Schedule", "Models/StreamResetRISCV64", "Models/TopicFindX86_64Contract",
     "Proofs/CopyARM64Steps", "Reference/McDropTail", "Reference/PBVarint", "Reference/SeenDropTail",
     "Requirements/IdxAddARM64Equal", "Requirements/IdxAddX86_64Equal", "Requirements/IdxDel",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/QFinNotify", "Requirements/StreamQueue",),
    ("Models/CopyARM64Contract", "Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/McDropTailARM64", "Models/McDropTailRISCV64",
     "Models/McDropTailX86_64", "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/SeenDropTailRISCV64", "Models/TopicGetScanX86_64", "Reference/McPut", "Reference/PBHead",
     "Requirements/IdxAddRISCV64Equal", "Requirements/IdxFindARM64Equal",
     "Requirements/IdxFindX86_64Equal", "Requirements/McDropTail", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/QFin", "Requirements/SeenDropTail",),
    ("Models/GSAllocX86_64", "Models/HeapAllocARM64", "Models/HeapAllocX86_64",
     "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/McPutARM64",
     "Models/McPutRISCV64", "Models/McPutX86_64", "Models/StreamQueueX86_64",
     "Models/StreamResetARM64", "Models/StreamResetX86_64", "Models/TopicGetScanX86_64Contract",
     "Proofs/CopyARM64Trace", "Reference/PBBytes", "Requirements/HeapFreeX86_64Equal",
     "Requirements/McPut", "Requirements/PeerEvictARM64Equal", "Requirements/PeerEvictX86_64Equal",),
    ("Models/IdxDelRISCV64Contract", "Models/PBBytesX86_64", "Models/QFinNotifyRISCV64Contract",
     "Models/StreamResetARM64Contract", "Models/StreamResetRISCV64Contract",
     "Models/StreamResetX86_64Contract", "Proofs/CopyARM64Loop", "Requirements/HeapFreeARM64Equal",
     "Requirements/HeapFreeRISCV64Equal", "Requirements/PBBytes",),
    ("Models/GSAllocX86_64Contract", "Models/HeapAllocARM64Contract",
     "Models/HeapAllocX86_64Contract", "Models/IdxDelARM64Contract", "Models/IdxDelRISCV64Schedule",
     "Models/IdxDelX86_64Contract", "Models/PBBytesX86_64Contract", "Models/QFinRISCV64Contract",
     "Proofs/CopyARM64Memory", "Requirements/StreamResetRISCV64Equal",),
    ("Models/IdxDelARM64Schedule", "Models/IdxDelX86_64Schedule", "Models/McDropTailRISCV64Contract",
     "Models/SeenDropTailRISCV64Contract", "Proofs/CopyARM64Finish",
     "Requirements/GSAllocX86_64Equal", "Requirements/HeapAllocARM64Equal",
     "Requirements/HeapAllocX86_64Equal", "Requirements/IdxDelRISCV64Equal",
     "Requirements/PBBytesX86_64Equal",),
    ("Models/McDropTailARM64Contract", "Models/McDropTailX86_64Contract",
     "Models/StreamQueueX86_64Contract", "Proofs/CopyARM64Frame", "Requirements/IdxDelARM64Equal",
     "Requirements/IdxDelX86_64Equal", "Requirements/McDropTailRISCV64Equal",
     "Requirements/SeenDropTailRISCV64Equal",),
    ("Models/McDropTailARM64Schedule", "Models/McDropTailX86_64Schedule",
     "Models/McPutRISCV64Contract", "Models/StreamQueueX86_64Schedule", "Proofs/CopyARM64Entry",),
    ("Requirements/McDropTailARM64Equal", "Requirements/McDropTailX86_64Equal",
     "Requirements/McPutRISCV64Equal", "Requirements/StreamQueueX86_64Equal",),
    ("Models/McPutARM64Segments", "Models/McPutX86_64Segments",),
    ("Models/McPutARM64Contract", "Models/McPutX86_64Contract",),
    ("Requirements/McPutARM64Equal", "Requirements/McPutX86_64Equal",),
)
SUBMISSION = (
    ("McPutARM64Steps", "McPutARM64Timing", "McPutRISCV64Decode", "McPutRISCV64Timing",
     "McPutReference", "McPutX86_64Steps", "McPutX86_64Timing",),
    ("McPutARM64Segments", "McPutRISCV64Fetch", "McPutX86_64Segments",),
    ("McPutARM64Memory", "McPutRISCV64Boundary", "McPutX86_64Memory",),
    ("McPutARM64Return", "McPutARM64Start", "McPutRISCV64Memory", "McPutX86_64Start",),
    ("McPutARM64Calls", "McPutRISCV64Ops", "McPutX86_64Calls", "McPutX86_64Return",),
    ("McPutARM64Work", "McPutRISCV64Recorded", "McPutX86_64Work",),
    ("McPutARM64Header", "McPutARM64Nested", "McPutRISCV64Delta", "McPutX86_64Header",
     "McPutX86_64Nested",),
    ("McPutARM64Record", "McPutARM64Reload", "McPutRISCV64Frame", "McPutX86_64Record",
     "McPutX86_64Reload",),
    ("McPutARM64KeyEnd", "McPutARM64KeyStart", "McPutARM64Loop", "McPutARM64Setup", "McPutARM64Stamp",
     "McPutRISCV64Control", "McPutRISCV64Stack", "McPutX86_64KeyEnd", "McPutX86_64KeyStart",
     "McPutX86_64Loop", "McPutX86_64Setup", "McPutX86_64Stamp",),
    ("McPutARM64Commit", "McPutARM64Wrap", "McPutRISCV64Transfer", "McPutX86_64Commit",
     "McPutX86_64Wrap",),
    ("McPutARM64Complete", "McPutRISCV64Branch", "McPutX86_64Complete",),
    ("McPutARM64Bound", "McPutRISCV64Start", "McPutX86_64Bound",),
    ("McPutARM64Equal", "McPutRISCV64Enter", "McPutRISCV64Post", "McPutRISCV64Restore",
     "McPutX86_64Equal",),
    ("McPutRISCV64Calls", "McPutRISCV64Reload",),
    ("McPutRISCV64Loop", "McPutRISCV64Words", "McPutRISCV64Wrap",),
    ("McPutRISCV64Fill0", "McPutRISCV64Fill1", "McPutRISCV64Fill2", "McPutRISCV64Publish",),
    ("McPutRISCV64Complete",),
    ("McPutRISCV64Bound",),
    ("McPutRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.McPut" then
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
    if len(prior) != 5880:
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
        filename = f"McPut{isa}Equal"
        prefix = f"Libp2p.McPut.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="mc-put-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
