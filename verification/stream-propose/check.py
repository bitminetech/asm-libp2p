#!/usr/bin/env python3
"""Check the outbound proposal Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/stream-propose")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "95085190ca5999d84d103fd0897d0551ae49d236"
PRIOR_CANDIDATE = "01a42d4e389702bb2d8e8e17b970732b44945992"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "GSAllocARM64Steps", "GSAllocRISCV64Decode", "GSAllocReference",
     "GsProposalARM64Steps", "GsProposalRISCV64Decode", "GsProposalX86_64Steps", "HeapFreeMetadata",
     "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique", "IdLessRISCV64Decode", "IdLessRISCV64Interleavings",
     "IdxAddARM64Steps", "IdxAddRISCV64Decode", "IdxAddRISCV64Interleavings", "IdxAddReduction",
     "IdxDelRISCV64Decode", "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings",
     "IdxFindReference", "IdxFindX86_64Steps", "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode",
     "MsProtoPutRISCV64Decode", "MsProtoPutRISCV64Interleavings", "MsProtoPutReference",
     "MsProtoPutX86_64Steps", "MsPutRISCV64Decode", "MsPutRISCV64Interleavings", "MsPutReference",
     "MsPutX86_64Steps", "MuxRstARM64Steps", "MuxRstRISCV64Decode", "MuxRstRISCV64Interleavings",
     "MuxRstRISCV64RAM", "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings",
     "OnStreamCloseReference", "OnStreamCloseX86_64Steps", "PeerEvictARM64Steps", "PeerEvictReference",
     "PeerEvictX86_64Steps", "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "SeenDropTailRISCV64Decode", "ShellLayoutRISCV64Decode", "ShellLayoutReference",
     "StreamMsOutARM64Steps", "StreamMsOutRISCV64Decode", "StreamMsProtoARM64Steps",
     "StreamMsProtoRISCV64Decode", "StreamQueueARM64Steps", "StreamQueueRISCV64Decode",),
    ("BehaviourPenaltyRISCV64Fetch", "GSAllocARM64Segments", "GSAllocRISCV64Fetch", "GSAllocRISCV64Unique",
     "GSAllocX86_64Effects", "GsProposalARM64Concurrency", "GsProposalARM64Serial",
     "GsProposalRISCV64Fetch", "GsProposalX86_64Concurrency", "GsProposalX86_64Serial", "HeapFreeFields",
     "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxAddRISCV64Fetch",
     "IdxAddRISCV64Steps", "IdxDelRISCV64Fetch", "IdxDelRISCV64Unique", "IdxDelReference",
     "IdxDelX86_64Effects", "IdxFindBounds", "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps",
     "IdxFindX86_64Locality", "IdxFindX86_64Segments", "KeepOutboundRISCV64Fetch",
     "ListOutboundRISCV64Fetch", "MsProtoPutRISCV64Fetch", "MsProtoPutRISCV64Steps",
     "MsProtoPutX86_64Locality", "MsProtoPutX86_64Segments", "MsPutRISCV64Fetch", "MsPutRISCV64Steps",
     "MsPutX86_64Locality", "MsPutX86_64Segments", "MuxRstARM64", "MuxRstRISCV64Fetch",
     "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments",
     "PeerEvictARM64Segments", "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch",
     "SeenDropTailRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps", "ShellLayoutRISCV64Steps",
     "StreamMsOutARM64Segments", "StreamMsOutRISCV64Fetch", "StreamMsOutX86_64Effects",
     "StreamMsProtoARM64Segments", "StreamMsProtoRISCV64Fetch", "StreamMsProtoX86_64Effects",
     "StreamQueueARM64Segments", "StreamQueueRISCV64Fetch", "StreamQueueX86_64Effects",),
    ("BehaviourPenaltyRISCV64Retire", "GSAllocX86_64Part0", "GSAllocX86_64Part1", "GSAllocX86_64Part2",
     "GsProposalARM64Equal", "GsProposalRISCV64Scalar", "GsProposalX86_64Equal", "HeapFreeWords",
     "IdLessRISCV64Boundary", "IdxAddRISCV64RAM", "IdxDelBounds", "IdxDelX86_64Part0", "IdxDelX86_64Part1",
     "IdxDelX86_64Part2", "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop",
     "IdxFindX86_64Schedule", "ListOutboundRISCV64Steps", "MsProtoPutARM64Steps", "MsProtoPutRISCV64RAM",
     "MsProtoPutX86_64Loop", "MsProtoPutX86_64Schedule", "MsPutARM64Steps", "MsPutRISCV64RAM",
     "MsPutX86_64Loop", "MsPutX86_64Schedule", "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps",
     "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready",
     "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps", "QStreamOfRISCV64Boundary",
     "QStreamOfRISCV64Steps", "StreamMsOutRISCV64Unique", "StreamMsOutX86_64Steps",
     "StreamMsProtoRISCV64Unique", "StreamMsProtoX86_64Steps", "StreamQueueRISCV64Unique",
     "StreamQueueX86_64Steps",),
    ("GSAllocRISCV64Boundary", "GSAllocWords", "GSAllocX86_64Steps", "GsProposalRISCV64RAM",
     "HeapFreeRISCV64Boundary", "IdLessRISCV64Support", "IdxAddRISCV64Boundary", "IdxDelARM64Length",
     "IdxDelARM64Steps", "IdxDelRISCV64Boundary", "IdxDelRISCV64Length", "IdxDelX86_64Length",
     "IdxDelX86_64Steps", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "MsProtoPutARM64Frame",
     "MsProtoPutARM64Schedule", "MsProtoPutRISCV64Boundary", "MsProtoPutX86_64Call", "MsPutARM64Frame",
     "MsPutARM64Schedule", "MsPutRISCV64Boundary", "MsPutX86_64Call", "MuxRstRISCV64Support",
     "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame",
     "PeerReleaseARM64Schedule", "QEventRISCV64Support", "QStreamOfRISCV64Support", "SeenDropTailReference",
     "SeenFindTransport", "StreamMsOutX86_64Segments", "StreamMsProtoX86_64Segments",
     "StreamQueueX86_64Segments",),
    ("GSAllocRISCV64Safe", "GSAllocX86_64Segments", "GsProposalRISCV64Locality", "IdxAddRISCV64Locality",
     "IdxDelARM64Segments", "IdxDelX86_64Segments", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse",
     "KeepOutboundRISCV64Boundary", "MsProtoPutARM64Loop", "MsProtoPutRISCV64Locality",
     "MsProtoPutX86_64Equal", "MsPutARM64Loop", "MsPutRISCV64Locality", "MsPutX86_64Equal",
     "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop",
     "SeenDropTailRISCV64Boundary", "SeenDropTailTransport", "StreamMsOutRISCV64Boundary",
     "StreamMsProtoRISCV64Boundary", "StreamQueueRISCV64Boundary", "StreamQueueReference",),
    ("GsProposalRISCV64Memory", "IdxAddRISCV64Path", "IdxFindRISCV64Path", "IdxFindX86_64Call",
     "KeepOutboundRISCV64Scalar", "MsProtoPutARM64Call", "MsProtoPutRISCV64Path", "MsPutARM64Call",
     "MsPutRISCV64Path", "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "StreamMsOutReference",
     "StreamMsProtoReference", "StreamQueueInputs",),
    ("GsProposalRISCV64Path", "IdxAddRISCV64Scalar", "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar",
     "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsProtoPutARM64Equal",
     "MsProtoPutRISCV64Observations", "MsProtoPutRISCV64Scalar", "MsPutARM64Equal",
     "MsPutRISCV64Observations", "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations",
     "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal", "StreamMsOutCodec", "StreamMsProtoCodec",),
    ("GsProposalRISCV64Steps", "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access",
     "MsProtoPutRISCV64Branches", "MsProtoPutRISCV64Ops", "MsPutRISCV64Branches", "MsPutRISCV64Ops",
     "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",),
    ("GSAllocARM64Memory", "GSAllocRISCV64Memory", "GsProposalRISCV64Schedule", "HeapFreeRISCV64Memory",
     "IdxDelARM64Memory", "IdxDelRISCV64Memory", "IdxDelX86_64Memory", "KeepOutboundRISCV64Memory",
     "MsProtoPutRISCV64Store", "MsPutRISCV64Store", "OnStreamCloseRISCV64Return", "PeerEvictX86_64Setup",
     "SeenDropTailRISCV64Memory", "StreamMsOutRISCV64Memory", "StreamMsProtoRISCV64Memory",
     "StreamQueueRISCV64Memory",),
    ("GSAllocARM64Back", "GSAllocARM64Safe", "GSAllocRISCV64Ops", "GSAllocX86_64Memory",
     "GsProposalRISCV64Equal", "HeapFreeRISCV64Ops", "IdxDelARM64Frame", "IdxDelRISCV64Ops",
     "IdxDelX86_64Frame", "KeepOutboundRISCV64BranchOps", "MsProtoPutRISCV64Return", "MsPutRISCV64Return",
     "OnStreamCloseRISCV64Ops", "SeenDropTailRISCV64Ops", "StreamMsOutRISCV64Ops",
     "StreamMsProtoRISCV64Ops", "StreamQueueRISCV64Ops",),
    ("GSAllocARM64Advance", "GSAllocARM64Exhausted", "GSAllocARM64Finish", "GSAllocARM64Grow",
     "GSAllocARM64Init", "GSAllocARM64Ready", "GSAllocARM64Split", "GSAllocARM64Start", "GSAllocARM64Take",
     "GSAllocARM64TakeNext", "GSAllocARM64Toolarge", "GSAllocRISCV64Recorded", "GSAllocX86_64Back",
     "GSAllocX86_64Safe", "HeapFreeRISCV64Recorded", "IdxDelARM64Init", "IdxDelARM64Rounds",
     "IdxDelRISCV64Recorded", "IdxDelX86_64Init", "IdxDelX86_64Rounds", "MsProtoPutRISCV64Loop",
     "MsPutRISCV64Loop", "SeenDropTailRISCV64Recorded", "StreamMsOutRISCV64Recorded",
     "StreamMsProtoRISCV64Recorded", "StreamQueueRISCV64Recorded",),
    ("GSAllocARM64Equal", "GSAllocRISCV64Branch", "GSAllocX86_64Advance", "GSAllocX86_64Exhausted",
     "GSAllocX86_64Finish", "GSAllocX86_64Grow", "GSAllocX86_64Init", "GSAllocX86_64Ready",
     "GSAllocX86_64Split", "GSAllocX86_64Start", "GSAllocX86_64Take", "GSAllocX86_64TakeNext",
     "GSAllocX86_64Toolarge", "HeapFreeRISCV64Scalar", "IdxDelARM64Bytes", "IdxDelRISCV64Branch",
     "IdxDelX86_64Bytes", "MsProtoPutRISCV64Setup", "MsPutRISCV64Setup", "SeenDropTailRISCV64Branch",
     "StreamQueueRISCV64Branch",),
    ("GSAllocX86_64Equal", "IdxDelARM64Hash", "IdxDelRISCV64Loads", "IdxDelX86_64Hash",
     "MsProtoPutRISCV64Call", "MsPutRISCV64Call", "StreamQueueRISCV64Control",),
    ("IdxDelARM64Start", "IdxDelRISCV64Intact", "IdxDelX86_64Start", "MsProtoPutRISCV64Equal",
     "MsPutRISCV64Equal",),
    ("GSAllocRISCV64Ready", "IdxDelARM64Probe", "IdxDelRISCV64Control", "IdxDelX86_64Probe",),
    ("GSAllocRISCV64Control", "IdxDelARM64Occupied", "IdxDelRISCV64Frame", "IdxDelX86_64Occupied",),
    ("GSAllocRISCV64Frame", "IdxDelARM64Finish", "IdxDelRISCV64Bytes", "IdxDelRISCV64Init",
     "IdxDelRISCV64Start", "IdxDelX86_64Finish", "IdxDelX86_64Jumps",),
    ("GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow",
     "GSAllocRISCV64Init", "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split",
     "GSAllocRISCV64Start", "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "IdxDelARM64Advance",
     "IdxDelRISCV64Rounds", "IdxDelX86_64Advance",),
    ("GSAllocRISCV64Equal", "IdxDelARM64Move", "IdxDelRISCV64Hash", "IdxDelX86_64Move",),
    ("IdxDelARM64Sides", "IdxDelRISCV64Probe", "IdxDelX86_64Sides",),
    ("IdxDelARM64Choose", "IdxDelRISCV64Advance", "IdxDelRISCV64Move", "IdxDelRISCV64Occupied",
     "IdxDelX86_64Choose",),
    ("IdxDelARM64Traverse", "IdxDelRISCV64Sides", "IdxDelX86_64Traverse",),
    ("IdxDelARM64Verify", "IdxDelRISCV64Choose", "IdxDelX86_64Verify",),
    ("IdxDelARM64Equal", "IdxDelRISCV64Traverse", "IdxDelX86_64Equal",),
    ("IdxDelRISCV64Verify", "StreamQueueARM64Memory", "StreamQueueX86_64Memory",),
    ("IdxDelRISCV64Footprint", "IdxDelRISCV64Safe", "StreamMsOutARM64Buffer", "StreamMsOutX86_64Buffer",
     "StreamMsProtoARM64Buffer", "StreamMsProtoX86_64Buffer", "StreamQueueARM64Start",
     "StreamQueueX86_64Start",),
    ("IdxDelRISCV64Equal", "StreamQueueARM64Alloc", "StreamQueueX86_64Alloc",),
    ("SeenDropTailRISCV64Start", "StreamQueueARM64Saved", "StreamQueueX86_64Saved",),
    ("SeenDropTailRISCV64Enter", "StreamQueueARM64Check", "StreamQueueX86_64Check",),
    ("StreamQueueARM64Prepare", "StreamQueueRISCV64Frame", "StreamQueueX86_64Prepare",),
    ("StreamQueueARM64Commit", "StreamQueueRISCV64Calls", "StreamQueueX86_64Commit",),
    ("StreamQueueARM64Copy", "StreamQueueRISCV64Entry", "StreamQueueRISCV64Start", "StreamQueueX86_64Copy",),
    ("StreamQueueARM64Loop", "StreamQueueRISCV64Alloc", "StreamQueueX86_64Loop",),
    ("StreamQueueARM64Success", "StreamQueueRISCV64After", "StreamQueueX86_64Success",),
    ("StreamQueueARM64Finish", "StreamQueueRISCV64Stack", "StreamQueueX86_64Finish",),
    ("StreamQueueARM64Equal", "StreamQueueRISCV64Byte", "StreamQueueRISCV64Check", "StreamQueueX86_64Equal",),
    ("StreamMsOutARM64Memory", "StreamMsOutX86_64Memory", "StreamMsProtoARM64Memory",
     "StreamMsProtoX86_64Memory", "StreamQueueRISCV64Inspect",),
    ("StreamMsOutARM64Start", "StreamMsOutX86_64Start", "StreamMsProtoARM64Start",
     "StreamMsProtoX86_64Start", "StreamQueueRISCV64Attach",),
    ("StreamMsOutARM64Encoded", "StreamMsOutX86_64Encoded", "StreamMsProtoARM64Encoded",
     "StreamMsProtoX86_64Encoded", "StreamQueueRISCV64Commit",),
    ("StreamMsOutARM64Packed", "StreamMsOutX86_64Packed", "StreamMsProtoARM64Packed",
     "StreamMsProtoX86_64Packed", "StreamQueueRISCV64Copy",),
    ("StreamMsOutARM64Encoder", "StreamMsOutX86_64Encoder", "StreamMsProtoARM64Encoder",
     "StreamMsProtoX86_64Encoder", "StreamQueueRISCV64Loop",),
    ("StreamMsOutARM64Middle", "StreamMsOutX86_64Middle", "StreamMsProtoARM64Middle",
     "StreamMsProtoX86_64Middle", "StreamQueueRISCV64Success",),
    ("StreamMsOutARM64Queue", "StreamMsOutX86_64Queue", "StreamMsProtoARM64Queue",
     "StreamMsProtoX86_64Queue", "StreamQueueRISCV64Finish",),
    ("StreamMsOutARM64Finish", "StreamMsOutX86_64Finish", "StreamMsProtoARM64Finish",
     "StreamMsProtoX86_64Finish", "StreamQueueRISCV64Equal",),
    ("StreamMsOutARM64Equal", "StreamMsOutRISCV64Frame", "StreamMsOutX86_64Equal",
     "StreamMsProtoARM64Equal", "StreamMsProtoRISCV64Frame", "StreamMsProtoX86_64Equal",),
    ("StreamMsOutRISCV64Calls", "StreamMsProtoRISCV64Calls",),
    ("StreamMsOutRISCV64Buffer", "StreamMsProtoRISCV64Buffer",),
    ("StreamMsOutRISCV64Stack", "StreamMsProtoRISCV64Stack",),
    ("StreamMsOutRISCV64Queue", "StreamMsOutRISCV64Start", "StreamMsProtoRISCV64Queue",
     "StreamMsProtoRISCV64Start",),
    ("StreamMsOutRISCV64Encoder", "StreamMsProtoRISCV64Encoder",),
    ("StreamMsOutRISCV64Middle", "StreamMsProtoRISCV64Middle",),
    ("StreamMsOutRISCV64Finish", "StreamMsProtoRISCV64Finish",),
    ("StreamMsOutRISCV64Equal", "StreamMsProtoRISCV64Equal",),
)
EXPECTED = (
    ("Models/IdxAddRISCV64", "Models/IdxFindRISCV64", "Models/MsProtoPutRISCV64", "Models/MsPutRISCV64",
     "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64", "Models/PeerReleaseRISCV64",
     "Models/QStreamOfRISCV64", "Models/RISCV64FFlags", "Reference/AppStream", "Reference/GsProposal",
     "Reference/Hash", "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd",
     "Reference/KeepOutbound", "Reference/McArgs", "Reference/MplexHeader", "Reference/MsProtoPut",
     "Reference/MsPut", "Reference/MuxRst", "Reference/PeerRelease", "Reference/QStreamBind",
     "Reference/SeenArgs", "Reference/ShellLayout",),
    ("Models/BehaviourPenaltyRISCV64", "Models/GsProposalARM64", "Models/GsProposalX86_64",
     "Models/IdxAddARM64", "Models/MsProtoPutARM64", "Models/MsProtoPutX86_64", "Models/MsPutARM64",
     "Models/MsPutX86_64", "Models/MuxRstARM64", "Models/MuxRstRISCV64RAM", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Reference/GSAlloc", "Reference/IdxFind", "Reference/OnStreamClose",
     "Reference/PBVarint", "Reference/PeerEvict", "Reference/QStreamOf", "Reference/SeenTail",
     "Reference/StreamReset", "Reference/TopicFind", "Requirements/HeapFree", "Requirements/IdLessRISCV64",),
    ("Models/GsProposalRISCV64", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxAddRISCV64Contract", "Models/IdxFindRISCV64Contract",
     "Models/IdxFindX86_64", "Models/MsProtoPutARM64Contract", "Models/MsProtoPutRISCV64Contract",
     "Models/MsProtoPutX86_64Contract", "Models/MsPutARM64Contract", "Models/MsPutRISCV64Contract",
     "Models/MsPutX86_64Contract", "Models/OnStreamCloseARM64", "Models/OnStreamCloseRISCV64Contract",
     "Models/OnStreamCloseX86_64", "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/TopicFindX86_64", "Reference/IdxDel", "Reference/PBHead",
     "Reference/SeenFind", "Reference/StreamQueue", "Requirements/GSAlloc", "Requirements/GsProposalARM64",
     "Requirements/GsProposalX86_64", "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstARM64",
     "Requirements/MuxRstRISCV64", "Requirements/QStreamOfRISCV64", "Requirements/StreamReset",),
    ("Models/GSAllocRISCV64", "Models/HeapFreeRISCV64", "Models/HeapFreeX86_64",
     "Models/IdxAddRISCV64Schedule", "Models/IdxDelARM64", "Models/IdxDelRISCV64", "Models/IdxDelX86_64",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/MsProtoPutRISCV64Schedule",
     "Models/MsPutRISCV64Schedule", "Models/MuxRstRISCV64Schedule", "Models/OnStreamCloseARM64Contract",
     "Models/OnStreamCloseRISCV64Schedule", "Models/OnStreamCloseX86_64Contract", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QStreamOfRISCV64Schedule", "Models/StreamQueueRISCV64",
     "Models/TopicFindX86_64Contract", "Reference/PBBytes", "Reference/SeenDropTail",
     "Reference/StreamMsOut", "Reference/StreamMsProto", "Requirements/GsProposalARM64Equal",
     "Requirements/GsProposalRISCV64", "Requirements/GsProposalX86_64Equal", "Requirements/IdxDel",
     "Requirements/MsProtoPutARM64Equal", "Requirements/MsProtoPutX86_64Equal",
     "Requirements/MsPutARM64Equal", "Requirements/MsPutX86_64Equal", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal", "Requirements/StreamQueue",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract", "Models/HeapFreeX86_64Contract",
     "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract", "Models/SeenDropTailRISCV64",
     "Models/StreamMsOutRISCV64", "Models/StreamMsProtoRISCV64", "Models/TopicGetScanX86_64",
     "Reference/StreamPropose", "Requirements/GsProposalRISCV64Equal", "Requirements/IdxFindX86_64Equal",
     "Requirements/MsProtoPutRISCV64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/PBBytes", "Requirements/SeenDropTail",
     "Requirements/StreamMsOut", "Requirements/StreamMsProto",),
    ("Models/GSAllocARM64", "Models/GSAllocX86_64", "Models/HeapFreeARM64Path",
     "Models/HeapFreeRISCV64Path", "Models/PBBytesARM64", "Models/PBBytesX86_64", "Models/StreamMsOutARM64",
     "Models/StreamMsOutX86_64", "Models/StreamMsProtoARM64", "Models/StreamMsProtoX86_64",
     "Models/StreamProposeARM64", "Models/StreamProposeRISCV64", "Models/StreamProposeX86_64",
     "Models/StreamQueueARM64", "Models/StreamQueueX86_64", "Models/StreamResetARM64",
     "Models/StreamResetX86_64", "Models/TopicGetScanX86_64Contract", "Requirements/HeapFreeX86_64Equal",
     "Requirements/StreamPropose",),
    ("Models/GSAllocRISCV64Contract", "Models/IdxDelRISCV64Contract", "Models/StreamResetARM64Contract",
     "Models/StreamResetX86_64Contract", "Requirements/HeapFreeARM64Equal",
     "Requirements/HeapFreeRISCV64Equal",),
    ("Models/GSAllocARM64Contract", "Models/GSAllocX86_64Contract", "Models/IdxDelARM64Contract",
     "Models/IdxDelRISCV64Schedule", "Models/IdxDelX86_64Contract", "Models/PBBytesARM64Contract",
     "Models/PBBytesX86_64Contract", "Requirements/GSAllocRISCV64Equal",),
    ("Models/IdxDelARM64Schedule", "Models/IdxDelX86_64Schedule", "Models/SeenDropTailRISCV64Contract",
     "Models/StreamQueueRISCV64Contract", "Requirements/GSAllocARM64Equal",
     "Requirements/GSAllocX86_64Equal", "Requirements/IdxDelRISCV64Equal", "Requirements/PBBytesARM64Equal",
     "Requirements/PBBytesX86_64Equal",),
    ("Models/StreamQueueARM64Contract", "Models/StreamQueueRISCV64Schedule",
     "Models/StreamQueueX86_64Contract", "Requirements/IdxDelARM64Equal", "Requirements/IdxDelX86_64Equal",
     "Requirements/SeenDropTailRISCV64Equal",),
    ("Models/StreamQueueARM64Schedule", "Models/StreamQueueX86_64Schedule",
     "Requirements/StreamQueueRISCV64Equal",),
    ("Models/StreamMsOutRISCV64Contract", "Models/StreamMsProtoRISCV64Contract",
     "Requirements/StreamQueueARM64Equal", "Requirements/StreamQueueX86_64Equal",),
    ("Models/StreamMsOutARM64Contract", "Models/StreamMsOutRISCV64Schedule",
     "Models/StreamMsOutX86_64Contract", "Models/StreamMsProtoARM64Contract",
     "Models/StreamMsProtoRISCV64Schedule", "Models/StreamMsProtoX86_64Contract",),
    ("Models/StreamMsOutARM64Schedule", "Models/StreamMsOutX86_64Schedule",
     "Models/StreamMsProtoARM64Schedule", "Models/StreamMsProtoX86_64Schedule",
     "Requirements/StreamMsOutRISCV64Equal", "Requirements/StreamMsProtoRISCV64Equal",),
    ("Models/StreamProposeRISCV64Contract", "Requirements/StreamMsOutARM64Equal",
     "Requirements/StreamMsOutX86_64Equal", "Requirements/StreamMsProtoARM64Equal",
     "Requirements/StreamMsProtoX86_64Equal",),
    ("Models/StreamProposeARM64Contract", "Models/StreamProposeRISCV64Schedule",
     "Models/StreamProposeX86_64Contract",),
    ("Models/StreamProposeARM64Schedule", "Models/StreamProposeX86_64Schedule",
     "Requirements/StreamProposeRISCV64Equal",),
    ("Requirements/StreamProposeARM64Equal", "Requirements/StreamProposeX86_64Equal",),
)
SUBMISSION = (
    ("StreamProposeARM64Steps", "StreamProposeRISCV64Decode", "StreamProposeRISCV64Unique",
     "StreamProposeReference", "StreamProposeX86_64Effects",),
    ("StreamProposeARM64Segments", "StreamProposeRISCV64Fetch", "StreamProposeX86_64Steps",),
    ("StreamProposeARM64Memory", "StreamProposeRISCV64Boundary", "StreamProposeX86_64Segments",),
    ("StreamProposeARM64Start", "StreamProposeRISCV64Memory", "StreamProposeX86_64Memory",),
    ("StreamProposeARM64App", "StreamProposeARM64Select", "StreamProposeRISCV64Ops",
     "StreamProposeX86_64Start",),
    ("StreamProposeARM64Encoder", "StreamProposeRISCV64Frame", "StreamProposeRISCV64Recorded",
     "StreamProposeX86_64App", "StreamProposeX86_64Select",),
    ("StreamProposeARM64Middle", "StreamProposeRISCV64Calls", "StreamProposeX86_64Encoder",),
    ("StreamProposeARM64Queue", "StreamProposeRISCV64Control", "StreamProposeX86_64Middle",),
    ("StreamProposeARM64Finish", "StreamProposeRISCV64Start", "StreamProposeX86_64Queue",),
    ("StreamProposeARM64Equal", "StreamProposeRISCV64App", "StreamProposeRISCV64Select",
     "StreamProposeX86_64Finish",),
    ("StreamProposeRISCV64Child", "StreamProposeRISCV64Encoder", "StreamProposeX86_64Equal",),
    ("StreamProposeRISCV64Middle",),
    ("StreamProposeRISCV64Queue",),
    ("StreamProposeRISCV64Finish",),
    ("StreamProposeRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+EthLib.Networking.Encoding.Uvarint", "+X86.Effects", "+X86.Theorems", "+X86.SoftFloat", "+Arm64.Trusted.ISA.Float",
    "Models.GsReadyRISCV64",
    "Models.IdLessRISCV64",
    "Models.KeepOutboundRISCV64",
    "Models.ListOutboundRISCV64",
    "Models.ListOutboundRISCV64Schedule",
    "Models.PBHead",
    "Models.PBVarint",
    "Models.QEventRISCV64",
    "Models.QEventRISCV64Schedule",
    "Models.RISCV64LinuxRAM",
    "Models.RISCV64Placement",
    "Models.ShellLayoutARM64",
    "Models.ShellLayoutRISCV64",
    "Models.ShellSizeRISCV64",
    "Models.VarintLengthARM64",
    "Models.VarintLengthRISCV64",
    "Models.VarintLengthX86_64Trace",
    "Models.VarintPutX86_64",
    "Models.YamuxHeaderRISCV64",
    "Models.YamuxHeaderX86_64Trace",
    "Proofs.Baseline",
    "Proofs.ConnHandleRISCV64Registers",
    "Proofs.ConnLiveX86_64",
    "Proofs.HandleX86_64Steps",
    "Proofs.MplexHeader",
    "Proofs.MplexHeaderARM64",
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
    "Proofs.ShellSizeRISCV64Boundary",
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
    "Proofs.VarintLengthRISCV64Call",
    "Proofs.VarintLengthRISCV64Concurrency",
    "Proofs.VarintLengthRISCV64Fetch",
    "Proofs.VarintLengthRISCV64Output",
    "Proofs.VarintLengthRISCV64RAM",
    "Proofs.VarintLengthX86_64Concurrency",
    "Proofs.VarintPut",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.StreamPropose" then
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
    if len(prior) != 3766:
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
            *mounts, image, "env", "LEAN_NUM_THREADS=2", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin",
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
        filename = f"StreamPropose{isa}Equal"
        prefix = f"Libp2p.StreamPropose.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="stream-propose-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
