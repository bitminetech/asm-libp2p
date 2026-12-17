#!/usr/bin/env python3
"""Check the protobuf byte field search Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/field-bytes")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "bca53f9775f06b687c3888255887a087bdfdae4b"
PRIOR_CANDIDATE = "de3cd875c3ee47e47166c867037d707f3b6270ad"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "CheckAddrRISCV64Decode", "GSAllocRISCV64Decode",
     "GSAllocReference", "GSPushFields", "GSPushRISCV64Decode", "GSRpcRISCV64Decode",
     "GSSendSubRISCV64Decode", "GossipOutReadyRISCV64Decode", "HeapFreeMetadata",
     "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique", "IdLessRISCV64Decode",
     "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxFindLayout", "IdxFindRISCV64Decode",
     "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode", "MsPutRISCV64Decode",
     "MsPutRISCV64Interleavings", "MsPutReference", "MuxRstRISCV64Decode",
     "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference",
     "OnStreamCloseX86_64Steps", "PbNextReference", "PeerConnsRISCV64Decode", "PeerEvictARM64Steps",
     "PeerEvictReference", "PeerEvictX86_64Steps", "PeerReleaseReference", "QEventRISCV64Decode",
     "QEventRISCV64Interleavings", "QFinRISCV64Decode", "QStreamOfRISCV64Decode",
     "QStreamOfRISCV64Interleavings", "RISCV64FFlags", "ShellLayoutReference",
     "StreamFreeRISCV64Decode", "StreamFreeRISCV64Timing", "StreamFreeReference",
     "StreamResetRISCV64Decode",),
    ("BehaviourPenaltyRISCV64Fetch", "CheckAddrRISCV64Fetch", "GSAllocRISCV64Fetch",
     "GSAllocRISCV64Unique", "GSPushRISCV64Fetch", "GSPushRISCV64Unique", "GSRpcRISCV64Fetch",
     "GSSendSubRISCV64Fetch", "GossipOutReadyRISCV64Fetch", "HeapFreeFields", "HeapFreeRISCV64Fetch",
     "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds", "IdxFindRISCV64Fetch",
     "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "MsPutRISCV64Fetch", "MsPutRISCV64Steps",
     "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps",
     "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch",
     "SeenFindReference", "ShellLayoutARM64Steps", "StreamFreeRISCV64Fetch",
     "StreamResetRISCV64Fetch", "StreamResetRISCV64Unique",),
    ("BehaviourPenaltyRISCV64Retire", "CheckAddrRISCV64Steps", "HeapFreeWords",
     "IdLessRISCV64Boundary", "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop",
     "IdxFindX86_64Schedule", "ListOutboundRISCV64Steps", "MsPutRISCV64RAM", "MuxRstRISCV64Boundary",
     "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM",
     "OnStreamCloseX86_64Ready", "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps",
     "QEventRISCV64Boundary", "QEventRISCV64Steps", "QStreamOfRISCV64Boundary",
     "QStreamOfRISCV64Steps",),
    ("GSAllocRISCV64Boundary", "GSAllocWords", "GSPushRISCV64Boundary", "GSRpcRISCV64Boundary",
     "GSSendSubRISCV64Boundary", "GossipOutReadyRISCV64Boundary", "HeapFreeRISCV64Boundary",
     "IdLessRISCV64Support", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "MsPutRISCV64Boundary",
     "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame",
     "PeerReleaseARM64Schedule", "QEventRISCV64Support", "QFinRISCV64Boundary",
     "QStreamOfRISCV64Support", "SeenFindTransport", "StreamFreeRISCV64Boundary", "StreamResetFields",
     "StreamResetRISCV64Boundary",),
    ("GSAllocRISCV64Safe", "GSRpcWords", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse",
     "KeepOutboundRISCV64Boundary", "MsPutRISCV64Locality", "OnStreamCloseARM64Ready",
     "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop", "StreamResetView",),
    ("GSRpcEdits", "GSRpcLimits", "IdxFindRISCV64Path", "IdxFindX86_64Call",
     "KeepOutboundRISCV64Scalar", "MsPutRISCV64Path", "OnStreamCloseRISCV64Path",
     "PeerReleaseARM64Call", "StreamResetTrailer",),
    ("GSSendExtWords", "GSSendSubWords", "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar",
     "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsPutRISCV64Observations",
     "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar",
     "PeerReleaseARM64Equal",),
    ("GSSendSubSpan", "GossipOutReadyReference", "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access",
     "MsPutRISCV64Branches", "MsPutRISCV64Ops", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory",
     "PeerEvictX86_64Memory",),
    ("GSAllocRISCV64Memory", "GSPushRISCV64Memory", "GSRpcRISCV64Memory", "GSSendSubRISCV64Memory",
     "GossipOutReadyRISCV64Memory", "HeapFreeRISCV64Memory", "KeepOutboundRISCV64Memory",
     "MsPutRISCV64Store", "OnStreamCloseRISCV64Return", "PeerEvictX86_64Setup", "QFinRISCV64Ops",
     "StreamFreeRISCV64Memory", "StreamResetRISCV64Memory",),
    ("GSAllocRISCV64Ops", "GSPushRISCV64Ops", "GSRpcRISCV64Ops", "GSSendSubRISCV64Ops",
     "GossipOutReadyRISCV64Ops", "HeapFreeRISCV64Ops", "KeepOutboundRISCV64BranchOps",
     "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops", "StreamFreeRISCV64Ops", "StreamResetRISCV64Ops",),
    ("GSAllocRISCV64Recorded", "GSPushRISCV64Recorded", "GSRpcRISCV64Recorded",
     "GSSendSubRISCV64Recorded", "GossipOutReadyRISCV64Recorded", "HeapFreeRISCV64Recorded",
     "MsPutRISCV64Loop", "StreamFreeRISCV64Recorded", "StreamResetRISCV64Recorded",),
    ("GSAllocRISCV64Branch", "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar", "MsPutRISCV64Setup",
     "StreamFreeRISCV64Delta", "StreamResetRISCV64Branch",),
    ("HeapFreeRISCV64Loop", "MsPutRISCV64Call",),
    ("HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0",
     "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01",
     "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0",
     "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1",
     "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1",
     "MsPutRISCV64Equal",),
    ("GSAllocRISCV64Ready", "HeapFreeRISCV64Walk",),
    ("GSAllocRISCV64Control", "HeapFreeRISCV64Finish",),
    ("GSAllocRISCV64Frame", "HeapFreeRISCV64Safety",),
    ("GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow",
     "GSAllocRISCV64Init", "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split",
     "GSAllocRISCV64Start", "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "HeapFreeRISCV64Equal",),
    ("GSAllocRISCV64Equal", "GSPushRISCV64Frame", "StreamResetRISCV64Frame",),
    ("GSPushRISCV64Finish", "GSPushRISCV64Transfer", "GSRpcRISCV64Frame", "GSRpcRISCV64Unique",
     "StreamResetRISCV64Setup",),
    ("GSPushRISCV64Nested", "GSRpcRISCV64Control", "GSRpcRISCV64Delta", "GSRpcRISCV64Transfer",
     "StreamResetRISCV64Transfer",),
    ("GSPushRISCV64Control", "GSRpcRISCV64Byte", "GSRpcRISCV64Spills", "StreamResetRISCV64Test",),
    ("GSPushRISCV64Read", "GSRpcRISCV64Nested", "GSRpcRISCV64Read", "GSRpcRISCV64Shifts",
     "StreamResetRISCV64Enter", "StreamResetRISCV64Finish",),
    ("GSPushRISCV64Tag", "GSRpcRISCV64Held", "StreamResetRISCV64Nested", "StreamResetRISCV64Trailer",),
    ("GSPushRISCV64Peer", "GSRpcRISCV64Check", "GSRpcRISCV64Finish", "GSRpcRISCV64Inner",
     "GSRpcRISCV64Key", "GSRpcRISCV64Lengths", "GSRpcRISCV64Outer", "GSRpcRISCV64Reserve",
     "GSRpcRISCV64Start", "StreamResetRISCV64Call", "StreamResetRISCV64Exit",),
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
)
EXPECTED = (
    ("Models/CheckAddrRISCV64", "Models/HandleX86_64", "Models/IdxFindRISCV64",
     "Models/MplexHeaderX86_64", "Models/MsPutRISCV64", "Models/MuxRstRISCV64",
     "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64", "Models/PeerReleaseRISCV64",
     "Models/QStreamOfRISCV64", "Models/RISCV64FFlags", "Models/TopicTidyRISCV64",
     "Models/VarintGetX86_64", "Models/VarintPutARM64", "Proofs/VarintPutRISCV64Concurrency",
     "Reference/AppStream", "Reference/CheckAddr", "Reference/GsReady", "Reference/Hash",
     "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd", "Reference/KeepOutbound",
     "Reference/McArgs", "Reference/MplexHeader", "Reference/MsPut", "Reference/MuxRst",
     "Reference/PBSize", "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs",
     "Reference/ShellEvent", "Reference/ShellLayout", "Reference/StreamIndex", "Reference/TopicTidy",
     "Reference/VarintGet",),
    ("Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/MplexHeaderARM64",
     "Models/MuxRstRISCV64RAM", "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64",
     "Models/VarintGet", "Proofs/HandleX86_64Steps", "Proofs/MplexHeaderRISCV64Concurrency",
     "Proofs/TopicTidyRISCV64Decode", "Proofs/VarintGetReference", "Reference/GSAlloc",
     "Reference/GSPush", "Reference/IdxFind", "Reference/OnStreamClose", "Reference/PbNext",
     "Reference/PeerEvict", "Reference/QStreamOf", "Reference/StreamRemoteFin",
     "Reference/StreamReset", "Requirements/HeapFree", "Requirements/IdLessRISCV64",),
    ("Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract",
     "Models/IdxFindX86_64", "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Proofs/MplexHeaderRISCV64Execution",
     "Proofs/TopicTidyRISCV64Steps", "Proofs/VarintGetLoop", "Reference/FieldBytes", "Reference/QFin",
     "Reference/SeenFind", "Reference/StreamFree", "Requirements/GSAlloc", "Requirements/GSPush",
     "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstRISCV64", "Requirements/PbNext",
     "Requirements/QStreamOfRISCV64", "Requirements/StreamRemoteFin", "Requirements/StreamReset",),
    ("Models/FieldBytesARM64", "Models/FieldBytesRISCV64", "Models/FieldBytesX86_64",
     "Models/GSAllocRISCV64", "Models/GSPushRISCV64", "Models/HeapFreeRISCV64",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64", "Models/QFinRISCV64",
     "Models/QStreamOfRISCV64Schedule", "Models/StreamFreeRISCV64", "Models/StreamResetRISCV64",
     "Proofs/VarintGetX86_64", "Reference/PBVarint", "Requirements/FieldBytes",
     "Requirements/MplexHeaderRISCV64Equal", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal", "Requirements/QFinNotify", "Requirements/StreamFree",),
    ("Models/FieldBytesARM64Contract", "Models/FieldBytesX86_64Contract",
     "Models/HeapFreeRISCV64Contract", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Proofs/VarintGetX86_64Replay", "Reference/PBHead",
     "Requirements/IdxFindX86_64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/QFin",),
    ("Models/FieldBytesRISCV64Contract", "Models/HeapFreeRISCV64Path",
     "Proofs/VarintGetX86_64Terminal", "Reference/GSRpc", "Requirements/FieldBytesARM64Equal",
     "Requirements/FieldBytesX86_64Equal",),
    ("Models/GSAllocRISCV64Contract", "Models/GSPushRISCV64Contract", "Models/GSRpcRISCV64",
     "Models/QFinNotifyRISCV64Contract", "Models/StreamResetRISCV64Contract",
     "Proofs/VarintGetX86_64Payload", "Reference/GSSendExt", "Reference/GSSendSub",
     "Requirements/FieldBytesRISCV64Equal", "Requirements/GSRpc", "Requirements/HeapFreeRISCV64Equal",),
    ("Models/GSRpcRISCV64Contract", "Models/GSSendExtRISCV64", "Models/GSSendSubRISCV64",
     "Models/QFinRISCV64Contract", "Reference/GossipOutReady", "Requirements/GSAllocRISCV64Equal",
     "Requirements/GSPushRISCV64Equal", "Requirements/GSSendExt", "Requirements/GSSendSub",
     "Requirements/StreamResetRISCV64Equal",),
    ("Models/GSSendExtRISCV64Contract", "Models/GSSendSubRISCV64Contract",
     "Models/GossipOutReadyRISCV64", "Models/StreamFreeRISCV64Contract",
     "Requirements/GSRpcRISCV64Equal", "Requirements/GossipOutReady",),
    ("Requirements/GSSendExtRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",
     "Requirements/StreamFreeRISCV64Equal",),
    ("Models/GossipOutReadyRISCV64Contract",),
)
SUBMISSION = (
    ("FieldBytesARM64Steps", "FieldBytesRISCV64Decode", "FieldBytesReference",
     "FieldBytesX86_64Steps",),
    ("FieldBytesARM64Segments", "FieldBytesRISCV64Fetch", "FieldBytesX86_64Segments",),
    ("FieldBytesARM64Memory", "FieldBytesRISCV64Boundary", "FieldBytesX86_64Memory",),
    ("FieldBytesARM64Invariant", "FieldBytesRISCV64Memory", "FieldBytesX86_64Invariant",),
    ("FieldBytesARM64Advance", "FieldBytesARM64Enter", "FieldBytesARM64FixedLast",
     "FieldBytesARM64FixedMore", "FieldBytesARM64Integer", "FieldBytesARM64Narrow",
     "FieldBytesARM64NarrowShort", "FieldBytesARM64NoInput", "FieldBytesARM64Overflow",
     "FieldBytesARM64Oversize", "FieldBytesARM64Selection", "FieldBytesARM64Short",
     "FieldBytesARM64Slice", "FieldBytesARM64Start", "FieldBytesARM64Tenth",
     "FieldBytesARM64Terminal", "FieldBytesARM64Unknown", "FieldBytesARM64Wide",
     "FieldBytesARM64WideShort", "FieldBytesARM64WireBytes", "FieldBytesARM64WireZero",
     "FieldBytesARM64Zero", "FieldBytesRISCV64Ops", "FieldBytesX86_64Advance",
     "FieldBytesX86_64Enter", "FieldBytesX86_64FixedLast", "FieldBytesX86_64FixedMore",
     "FieldBytesX86_64Integer", "FieldBytesX86_64Narrow", "FieldBytesX86_64NarrowShort",
     "FieldBytesX86_64NoInput", "FieldBytesX86_64Overflow", "FieldBytesX86_64Oversize",
     "FieldBytesX86_64Selection", "FieldBytesX86_64Short", "FieldBytesX86_64Slice",
     "FieldBytesX86_64Start", "FieldBytesX86_64Tenth", "FieldBytesX86_64Terminal",
     "FieldBytesX86_64Unknown", "FieldBytesX86_64Wide", "FieldBytesX86_64WideShort",
     "FieldBytesX86_64WireBytes", "FieldBytesX86_64WireZero", "FieldBytesX86_64Zero",),
    ("FieldBytesARM64Absent", "FieldBytesARM64Exit", "FieldBytesARM64Hit", "FieldBytesARM64SkipBytes",
     "FieldBytesARM64SkipScalar", "FieldBytesRISCV64Recorded", "FieldBytesX86_64Absent",
     "FieldBytesX86_64Exit", "FieldBytesX86_64Hit", "FieldBytesX86_64SkipBytes",
     "FieldBytesX86_64SkipScalar",),
    ("FieldBytesARM64Execution", "FieldBytesRISCV64Delta", "FieldBytesX86_64Execution",),
    ("FieldBytesARM64Equal", "FieldBytesRISCV64Frame", "FieldBytesX86_64Equal",),
    ("FieldBytesRISCV64Control",),
    ("FieldBytesRISCV64Invariant",),
    ("FieldBytesRISCV64Advance", "FieldBytesRISCV64Enter", "FieldBytesRISCV64FixedLast",
     "FieldBytesRISCV64FixedMore", "FieldBytesRISCV64Integer", "FieldBytesRISCV64Narrow",
     "FieldBytesRISCV64NarrowShort", "FieldBytesRISCV64NoInput", "FieldBytesRISCV64Overflow",
     "FieldBytesRISCV64Oversize", "FieldBytesRISCV64Selection", "FieldBytesRISCV64Short",
     "FieldBytesRISCV64Slice", "FieldBytesRISCV64Start", "FieldBytesRISCV64Tenth",
     "FieldBytesRISCV64Terminal", "FieldBytesRISCV64Trace", "FieldBytesRISCV64Unknown",
     "FieldBytesRISCV64Wide", "FieldBytesRISCV64WideShort", "FieldBytesRISCV64WireBytes",
     "FieldBytesRISCV64WireZero", "FieldBytesRISCV64Zero",),
    ("FieldBytesRISCV64Absent", "FieldBytesRISCV64Exit", "FieldBytesRISCV64Hit",
     "FieldBytesRISCV64SkipBytes", "FieldBytesRISCV64SkipScalar",),
    ("FieldBytesRISCV64Execution",),
    ("FieldBytesRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.FieldBytes" then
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
    if len(prior) != 6288:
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
        filename = f"FieldBytes{isa}Equal"
        prefix = f"Libp2p.FieldBytes.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="field-bytes-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
