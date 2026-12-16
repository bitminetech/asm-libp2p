#!/usr/bin/env python3
"""Check the outbound gossip readiness Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/gossip-out-ready")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "90a9a65465823737faced3d4bdd98a4221b6d13f"
PRIOR_CANDIDATE = "c7156f3d9fe01a1db08443adfa0594493bb37674"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "GSAllocARM64Steps", "GSAllocRISCV64Decode", "GSAllocReference",
     "GSPushARM64Steps", "GSPushFields", "GSPushRISCV64Decode", "GSRpcARM64Steps",
     "GSRpcRISCV64Decode", "GSSendExtARM64Steps", "GSSendExtRISCV64Decode", "GSSendSubARM64Steps",
     "GSSendSubRISCV64Decode", "HeapFreeARM64Steps", "HeapFreeMetadata", "HeapFreeRISCV64Decode",
     "HeapFreeRISCV64Unique", "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps",
     "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference",
     "IdxFindX86_64Steps", "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode",
     "MsPutRISCV64Decode", "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps",
     "MuxRstRISCV64Decode", "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings",
     "OnStreamCloseReference", "OnStreamCloseX86_64Steps", "PeerConnsRISCV64Decode",
     "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps", "PeerOtherX86_64Steps",
     "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QFinRISCV64Decode",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "ShellLayoutReference",),
    ("BehaviourPenaltyRISCV64Fetch", "GSAllocARM64Segments", "GSAllocRISCV64Fetch",
     "GSAllocRISCV64Unique", "GSAllocX86_64Effects", "GSPushARM64Segments", "GSPushRISCV64Fetch",
     "GSPushRISCV64Unique", "GSPushX86_64Effects", "GSRpcARM64Segments", "GSRpcRISCV64Fetch",
     "GSRpcX86_64Effects", "GSSendExtARM64Segments", "GSSendExtRISCV64Fetch",
     "GSSendExtX86_64Effects", "GSSendSubARM64Segments", "GSSendSubRISCV64Fetch",
     "GSSendSubX86_64Effects", "HeapFreeARM64Segments", "HeapFreeFields", "HeapFreeRISCV64Fetch",
     "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds", "IdxFindRISCV64Fetch",
     "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "McSentX86_64Steps", "MsPutRISCV64Fetch",
     "MsPutRISCV64Steps", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch",
     "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps",
     "PeerEvictARM64Segments", "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QFinRISCV64Fetch",
     "QStreamOfRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",),
    ("BehaviourPenaltyRISCV64Retire", "GSAllocX86_64Part0", "GSAllocX86_64Part1",
     "GSAllocX86_64Part2", "GSPushX86_64Steps", "GSRpcX86_64Count", "GSRpcX86_64Inner",
     "GSRpcX86_64Outer", "GSSendExtX86_64Steps", "GSSendSubX86_64Count", "GSSendSubX86_64Inner",
     "GSSendSubX86_64Outer", "HeapFreeWords", "HeapFreeX86_64Effect", "IdLessRISCV64Boundary",
     "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop", "IdxFindX86_64Schedule",
     "ListOutboundRISCV64Steps", "MsPutRISCV64RAM", "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps",
     "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready",
     "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps",),
    ("GSAllocRISCV64Boundary", "GSAllocWords", "GSAllocX86_64Steps", "GSPushRISCV64Boundary",
     "GSPushX86_64Segments", "GSRpcRISCV64Boundary", "GSRpcX86_64Steps", "GSSendExtRISCV64Boundary",
     "GSSendExtX86_64Segments", "GSSendSubRISCV64Boundary", "GSSendSubX86_64Steps",
     "HeapFreeRISCV64Boundary", "HeapFreeX86_64Steps0", "HeapFreeX86_64Steps1",
     "HeapFreeX86_64Steps2", "IdLessRISCV64Support", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes",
     "MsPutRISCV64Boundary", "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary",
     "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule", "QEventRISCV64Support",
     "QFinRISCV64Boundary", "QStreamOfRISCV64Support", "SeenFindTransport",),
    ("GSAllocRISCV64Safe", "GSAllocX86_64Segments", "GSRpcWords", "GSRpcX86_64Segments",
     "GSSendSubX86_64Segments", "HeapFreeX86_64Steps", "IdxFindRISCV64Locality",
     "IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary", "MsPutRISCV64Locality",
     "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop",),
    ("GSRpcEdits", "GSRpcLimits", "HeapFreeX86_64Segments", "IdxFindRISCV64Path", "IdxFindX86_64Call",
     "KeepOutboundRISCV64Scalar", "MsPutRISCV64Path", "OnStreamCloseRISCV64Path",
     "PeerReleaseARM64Call",),
    ("GSSendExtWords", "GSSendSubWords", "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar",
     "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsPutRISCV64Observations",
     "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar",
     "PeerReleaseARM64Equal",),
    ("GSSendSubSpan", "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access", "MsPutRISCV64Branches",
     "MsPutRISCV64Ops", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",),
    ("GSAllocARM64Memory", "GSAllocRISCV64Memory", "GSPushRISCV64Memory", "GSRpcRISCV64Memory",
     "GSSendExtRISCV64Memory", "GSSendSubRISCV64Memory", "HeapFreeARM64Memory",
     "HeapFreeRISCV64Memory", "KeepOutboundRISCV64Memory", "MsPutRISCV64Store",
     "OnStreamCloseRISCV64Return", "PeerEvictX86_64Setup", "QFinRISCV64Ops",),
    ("GSAllocARM64Back", "GSAllocARM64Safe", "GSAllocRISCV64Ops", "GSAllocX86_64Memory",
     "GSPushRISCV64Ops", "GSRpcRISCV64Ops", "GSSendExtRISCV64Ops", "GSSendSubRISCV64Ops",
     "HeapFreeARM64ABI", "HeapFreeARM64Entry", "HeapFreeARM64Flags", "HeapFreeARM64Probe",
     "HeapFreeARM64Top", "HeapFreeRISCV64Ops", "HeapFreeX86_64Memory", "KeepOutboundRISCV64BranchOps",
     "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops",),
    ("GSAllocARM64Advance", "GSAllocARM64Exhausted", "GSAllocARM64Finish", "GSAllocARM64Grow",
     "GSAllocARM64Init", "GSAllocARM64Ready", "GSAllocARM64Split", "GSAllocARM64Start",
     "GSAllocARM64Take", "GSAllocARM64TakeNext", "GSAllocARM64Toolarge", "GSAllocRISCV64Recorded",
     "GSAllocX86_64Back", "GSAllocX86_64Safe", "GSPushRISCV64Recorded", "GSRpcRISCV64Recorded",
     "GSSendExtRISCV64Recorded", "GSSendSubRISCV64Recorded", "HeapFreeARM64Detach00",
     "HeapFreeARM64Detach01", "HeapFreeARM64Detach10", "HeapFreeARM64Detach11",
     "HeapFreeARM64Insert0", "HeapFreeARM64Insert1", "HeapFreeARM64Setup", "HeapFreeRISCV64Recorded",
     "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1", "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1",
     "HeapFreeX86_64Leave", "HeapFreeX86_64Parts", "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1",
     "HeapFreeX86_64Setup", "HeapFreeX86_64Top0", "HeapFreeX86_64Top1", "MsPutRISCV64Loop",),
    ("GSAllocARM64Equal", "GSAllocRISCV64Branch", "GSAllocX86_64Advance", "GSAllocX86_64Exhausted",
     "GSAllocX86_64Finish", "GSAllocX86_64Grow", "GSAllocX86_64Init", "GSAllocX86_64Ready",
     "GSAllocX86_64Split", "GSAllocX86_64Start", "GSAllocX86_64Take", "GSAllocX86_64TakeNext",
     "GSAllocX86_64Toolarge", "HeapFreeARM64Walk", "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar",
     "HeapFreeX86_64Detach00", "HeapFreeX86_64Detach01", "HeapFreeX86_64Detach10",
     "HeapFreeX86_64Detach11", "HeapFreeX86_64Promote", "MsPutRISCV64Setup",),
    ("GSAllocX86_64Equal", "GSRpcARM64Memory", "HeapFreeARM64Equal", "HeapFreeRISCV64Loop",
     "HeapFreeX86_64Walk", "MsPutRISCV64Call",),
    ("GSPushARM64Memory", "GSRpcARM64Read", "GSRpcX86_64Memory", "HeapFreeRISCV64Begin0",
     "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1",
     "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10",
     "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1",
     "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote",
     "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1", "HeapFreeX86_64Equal",
     "MsPutRISCV64Equal",),
    ("GSAllocRISCV64Ready", "GSPushARM64Setup", "GSPushX86_64Memory", "GSRpcARM64Init",
     "GSRpcX86_64Read", "HeapFreeRISCV64Walk",),
    ("GSAllocRISCV64Control", "GSPushARM64Call", "GSPushX86_64Setup", "GSRpcARM64Lengths",
     "GSRpcX86_64Init", "HeapFreeRISCV64Finish",),
    ("GSAllocRISCV64Frame", "GSPushARM64Restore", "GSPushX86_64Call", "GSRpcARM64Before",
     "GSRpcX86_64Lengths", "HeapFreeRISCV64Safety",),
    ("GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow",
     "GSAllocRISCV64Init", "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split",
     "GSAllocRISCV64Start", "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "GSPushARM64Probe",
     "GSPushX86_64Restore", "GSRpcARM64Call", "GSRpcX86_64Before", "HeapFreeRISCV64Equal",),
    ("GSAllocRISCV64Equal", "GSPushARM64Tag", "GSPushRISCV64Frame", "GSPushX86_64Probe",
     "GSRpcARM64Resume", "GSRpcX86_64Call",),
    ("GSPushARM64Peer", "GSPushRISCV64Finish", "GSPushRISCV64Transfer", "GSPushX86_64Tag",
     "GSRpcARM64Check", "GSRpcRISCV64Frame", "GSRpcRISCV64Unique", "GSRpcX86_64Resume",),
    ("GSPushARM64Size", "GSPushRISCV64Nested", "GSPushX86_64Peer", "GSRpcARM64Bytes",
     "GSRpcRISCV64Control", "GSRpcRISCV64Delta", "GSRpcRISCV64Transfer", "GSRpcX86_64Check",),
    ("GSPushARM64Gates", "GSPushRISCV64Control", "GSPushX86_64Size", "GSRpcARM64Emit",
     "GSRpcRISCV64Byte", "GSRpcRISCV64Spills", "GSRpcX86_64Bytes",),
    ("GSPushARM64Release", "GSPushRISCV64Read", "GSPushX86_64Gates", "GSRpcARM64Key",
     "GSRpcRISCV64Nested", "GSRpcRISCV64Read", "GSRpcRISCV64Shifts", "GSRpcX86_64Emit",),
    ("GSPushARM64Chunk", "GSPushRISCV64Tag", "GSPushX86_64Release", "GSRpcARM64Phase",
     "GSRpcRISCV64Held", "GSRpcX86_64Key",),
    ("GSPushARM64Attach", "GSPushRISCV64Peer", "GSPushX86_64Chunk", "GSRpcARM64Restore",
     "GSRpcRISCV64Check", "GSRpcRISCV64Finish", "GSRpcRISCV64Inner", "GSRpcRISCV64Key",
     "GSRpcRISCV64Lengths", "GSRpcRISCV64Outer", "GSRpcRISCV64Reserve", "GSRpcRISCV64Start",
     "GSRpcX86_64Phase",),
    ("GSPushARM64Equal", "GSPushRISCV64Size", "GSPushX86_64Attach", "GSRpcARM64Equal",
     "GSRpcRISCV64Before", "GSRpcRISCV64Emit", "GSRpcX86_64Restore",),
    ("GSPushRISCV64Gates", "GSPushX86_64Equal", "GSRpcRISCV64Phase", "GSRpcX86_64Equal",
     "GSSendExtARM64Memory", "GSSendSubARM64Memory",),
    ("GSPushRISCV64Chunk", "GSPushRISCV64Release", "GSRpcRISCV64Safety", "GSSendExtARM64Init",
     "GSSendExtX86_64Memory", "GSSendSubARM64Init", "GSSendSubX86_64Memory",),
    ("GSPushRISCV64Attach", "GSRpcRISCV64Equal", "GSSendExtARM64Before", "GSSendExtX86_64Init",
     "GSSendSubARM64Call", "GSSendSubARM64Lengths", "GSSendSubX86_64Init",),
    ("GSPushRISCV64Call", "GSSendExtARM64Call", "GSSendExtX86_64Before", "GSSendSubARM64Before",
     "GSSendSubARM64Reserve", "GSSendSubX86_64Call", "GSSendSubX86_64Lengths",),
    ("GSPushRISCV64Safety", "GSSendExtARM64Reserve", "GSSendExtX86_64Call", "GSSendSubARM64Read",
     "GSSendSubX86_64Before", "GSSendSubX86_64Reserve",),
    ("GSPushRISCV64Equal", "GSSendExtARM64Read", "GSSendExtX86_64Reserve", "GSSendSubARM64Check",
     "GSSendSubX86_64Read",),
    ("GSSendExtARM64Check", "GSSendExtRISCV64Frame", "GSSendExtRISCV64Unique", "GSSendExtX86_64Read",
     "GSSendSubARM64Fill", "GSSendSubRISCV64Frame", "GSSendSubRISCV64Unique", "GSSendSubX86_64Check",),
    ("GSSendExtARM64Fill", "GSSendExtRISCV64Control", "GSSendExtRISCV64Delta", "GSSendExtX86_64Check",
     "GSSendSubARM64Bytes", "GSSendSubARM64Trace", "GSSendSubRISCV64Control", "GSSendSubRISCV64Delta",
     "GSSendSubX86_64Fill",),
    ("GSSendExtARM64Send", "GSSendExtRISCV64Byte", "GSSendExtRISCV64Spills", "GSSendExtX86_64Fill",
     "GSSendSubARM64Emit", "GSSendSubARM64Resume", "GSSendSubRISCV64Byte", "GSSendSubRISCV64Spills",
     "GSSendSubRISCV64Transfer", "GSSendSubX86_64Bytes", "GSSendSubX86_64Trace",),
    ("GSSendExtARM64Trace", "GSSendExtRISCV64Start", "GSSendExtX86_64Send", "GSSendSubARM64Targets",
     "GSSendSubRISCV64Nested", "GSSendSubRISCV64Shifts", "GSSendSubX86_64Emit",
     "GSSendSubX86_64Resume",),
    ("GSSendExtARM64Resume", "GSSendExtRISCV64Transfer", "GSSendExtX86_64Trace", "GSSendSubARM64Key",
     "GSSendSubRISCV64Congruence", "GSSendSubX86_64Targets",),
    ("GSSendExtARM64Body", "GSSendExtRISCV64Before", "GSSendExtX86_64Resume", "GSSendSubARM64Copy",
     "GSSendSubRISCV64Held", "GSSendSubX86_64Key",),
    ("GSSendExtARM64Restore", "GSSendExtRISCV64Nested", "GSSendExtX86_64Body",
     "GSSendSubARM64CopyRun", "GSSendSubRISCV64ByteRead", "GSSendSubRISCV64Finish",
     "GSSendSubRISCV64Inner", "GSSendSubRISCV64Outer", "GSSendSubRISCV64Resume",
     "GSSendSubRISCV64Start", "GSSendSubX86_64Copy",),
    ("GSSendExtARM64Equal", "GSSendExtRISCV64Congruence", "GSSendExtX86_64Restore",
     "GSSendSubARM64Queue", "GSSendSubARM64Supply", "GSSendSubARM64Want", "GSSendSubRISCV64Check",
     "GSSendSubRISCV64Emit", "GSSendSubRISCV64Lengths", "GSSendSubX86_64CopyRun",),
    ("GSSendExtRISCV64Resume", "GSSendExtX86_64Equal", "GSSendSubARM64Send", "GSSendSubRISCV64Before",
     "GSSendSubRISCV64Fill", "GSSendSubRISCV64Read", "GSSendSubX86_64Queue", "GSSendSubX86_64Supply",
     "GSSendSubX86_64Want",),
    ("GSSendExtRISCV64Fill", "GSSendSubARM64Body", "GSSendSubRISCV64Bound", "GSSendSubRISCV64Write",
     "GSSendSubX86_64Send",),
    ("GSSendExtRISCV64Send", "GSSendSubARM64Restore", "GSSendSubRISCV64Copy",
     "GSSendSubRISCV64Safety", "GSSendSubX86_64Body",),
    ("GSSendExtRISCV64Body", "GSSendSubARM64Equal", "GSSendSubRISCV64CopyRun",
     "GSSendSubX86_64Restore",),
    ("GSSendExtRISCV64Finish", "GSSendSubRISCV64Options", "GSSendSubX86_64Equal",),
    ("GSSendExtRISCV64Safety", "GSSendSubRISCV64Queue",),
    ("GSSendExtRISCV64Equal", "GSSendSubRISCV64Send",),
    ("GSSendSubRISCV64Body",),
    ("GSSendSubRISCV64Equal",),
)
EXPECTED = (
    ("Models/IdxFindRISCV64", "Models/MplexHeaderX86_64", "Models/MsPutRISCV64",
     "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64",
     "Models/PeerReleaseRISCV64", "Models/QStreamOfRISCV64", "Models/RISCV64FFlags",
     "Models/TopicTidyRISCV64", "Models/VarintPutARM64", "Reference/AppStream", "Reference/GsReady",
     "Reference/Hash", "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd",
     "Reference/KeepOutbound", "Reference/McArgs", "Reference/McSent", "Reference/MplexHeader",
     "Reference/MsPut", "Reference/MuxRst", "Reference/PBSize", "Reference/PeerOther",
     "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellEvent",
     "Reference/ShellLayout", "Reference/TopicTidy",),
    ("Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/McSentX86_64",
     "Models/MplexHeaderARM64", "Models/MsPutX86_64", "Models/MuxRstRISCV64RAM",
     "Models/PeerOtherX86_64", "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64",
     "Proofs/TopicTidyRISCV64Decode", "Reference/GSAlloc", "Reference/GSPush", "Reference/IdxFind",
     "Reference/OnStreamClose", "Reference/PeerEvict", "Reference/QStreamOf",
     "Reference/StreamRemoteFin", "Reference/StreamReset", "Requirements/HeapFree",
     "Requirements/IdLessRISCV64",),
    ("Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract",
     "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64", "Models/MsPutRISCV64Contract",
     "Models/OnStreamCloseARM64", "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64",
     "Models/PBVarint", "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Proofs/TopicTidyRISCV64Steps", "Reference/QFin",
     "Reference/SeenFind", "Requirements/GSAlloc", "Requirements/GSPush",
     "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstRISCV64",
     "Requirements/QStreamOfRISCV64", "Requirements/StreamRemoteFin", "Requirements/StreamReset",),
    ("Models/GSAllocRISCV64", "Models/GSPushRISCV64", "Models/HeapFreeRISCV64",
     "Models/HeapFreeX86_64", "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract",
     "Models/MsPutRISCV64Schedule", "Models/OnStreamCloseARM64Contract",
     "Models/OnStreamCloseRISCV64Schedule", "Models/OnStreamCloseX86_64Contract", "Models/PBHead",
     "Models/PeerEvictARM64", "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64",
     "Models/QFinRISCV64", "Models/QStreamOfRISCV64Schedule", "Reference/PBVarint",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/QFinNotify",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Reference/PBHead", "Requirements/IdxFindX86_64Equal",
     "Requirements/MsPutRISCV64Equal", "Requirements/OnStreamCloseARM64Equal",
     "Requirements/OnStreamCloseRISCV64Equal", "Requirements/OnStreamCloseX86_64Equal",
     "Requirements/QFin",),
    ("Models/GSAllocARM64", "Models/GSAllocX86_64", "Models/GSPushARM64", "Models/GSPushX86_64",
     "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/StreamResetARM64",
     "Models/StreamResetX86_64", "Reference/GSRpc", "Requirements/HeapFreeX86_64Equal",),
    ("Models/GSAllocRISCV64Contract", "Models/GSPushARM64Contract", "Models/GSPushRISCV64Contract",
     "Models/GSPushX86_64Contract", "Models/GSRpcARM64", "Models/GSRpcRISCV64", "Models/GSRpcX86_64",
     "Models/QFinNotifyRISCV64Contract", "Models/StreamResetARM64Contract",
     "Models/StreamResetX86_64Contract", "Reference/GSSendExt", "Reference/GSSendSub",
     "Requirements/GSRpc", "Requirements/HeapFreeARM64Equal", "Requirements/HeapFreeRISCV64Equal",),
    ("Models/GSAllocARM64Contract", "Models/GSAllocX86_64Contract", "Models/GSRpcRISCV64Contract",
     "Models/GSSendExtARM64", "Models/GSSendExtRISCV64", "Models/GSSendExtX86_64",
     "Models/GSSendSubARM64", "Models/GSSendSubRISCV64", "Models/GSSendSubX86_64",
     "Models/QFinRISCV64Contract", "Reference/GossipOutReady", "Requirements/GSAllocRISCV64Equal",
     "Requirements/GSPushARM64Equal", "Requirements/GSPushRISCV64Equal",
     "Requirements/GSPushX86_64Equal", "Requirements/GSSendExt", "Requirements/GSSendSub",),
    ("Models/GSRpcARM64Contract", "Models/GSRpcX86_64Contract", "Models/GSSendExtRISCV64Contract",
     "Models/GSSendSubRISCV64Contract", "Models/GossipOutReadyARM64", "Models/GossipOutReadyRISCV64",
     "Models/GossipOutReadyX86_64", "Requirements/GSAllocARM64Equal",
     "Requirements/GSAllocX86_64Equal", "Requirements/GSRpcRISCV64Equal",
     "Requirements/GossipOutReady",),
    ("Models/GSSendExtARM64Contract", "Models/GSSendExtX86_64Contract",
     "Models/GSSendSubARM64Contract", "Models/GSSendSubX86_64Contract",
     "Requirements/GSRpcARM64Equal", "Requirements/GSRpcX86_64Equal",
     "Requirements/GSSendExtRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",),
    ("Models/GSSendExtARM64Run", "Models/GSSendExtX86_64Run", "Models/GSSendSubARM64Run",
     "Models/GSSendSubX86_64Run", "Models/GossipOutReadyRISCV64Contract",),
    ("Requirements/GSSendExtARM64Equal", "Requirements/GSSendExtX86_64Equal",
     "Requirements/GSSendSubARM64Equal", "Requirements/GSSendSubX86_64Equal",
     "Requirements/GossipOutReadyRISCV64Equal",),
    ("Models/GossipOutReadyARM64Contract", "Models/GossipOutReadyX86_64Contract",),
    ("Requirements/GossipOutReadyARM64Equal", "Requirements/GossipOutReadyX86_64Equal",),
)
SUBMISSION = (
    ("GossipOutReadyARM64Steps", "GossipOutReadyRISCV64Decode", "GossipOutReadyReference",
     "GossipOutReadyX86_64Effects",),
    ("GossipOutReadyARM64Segments", "GossipOutReadyRISCV64Fetch", "GossipOutReadyX86_64Count",
     "GossipOutReadyX86_64Exit", "GossipOutReadyX86_64Inner", "GossipOutReadyX86_64Outer",),
    ("GossipOutReadyARM64Memory", "GossipOutReadyRISCV64Boundary", "GossipOutReadyX86_64Steps",),
    ("GossipOutReadyARM64Again", "GossipOutReadyARM64Flags", "GossipOutReadyARM64Restore",
     "GossipOutReadyARM64Test", "GossipOutReadyRISCV64Memory", "GossipOutReadyX86_64Segments",),
    ("GossipOutReadyARM64Begin", "GossipOutReadyARM64Called", "GossipOutReadyARM64Enter",
     "GossipOutReadyARM64Middle", "GossipOutReadyRISCV64Ops", "GossipOutReadyX86_64Memory",),
    ("GossipOutReadyARM64Extend", "GossipOutReadyRISCV64Recorded", "GossipOutReadyX86_64Again",
     "GossipOutReadyX86_64Flags", "GossipOutReadyX86_64Restore", "GossipOutReadyX86_64Test",),
    ("GossipOutReadyARM64Loop", "GossipOutReadyRISCV64Delta", "GossipOutReadyX86_64Begin",
     "GossipOutReadyX86_64Called", "GossipOutReadyX86_64Enter", "GossipOutReadyX86_64Middle",),
    ("GossipOutReadyARM64Equal", "GossipOutReadyRISCV64Frame", "GossipOutReadyX86_64Extend",),
    ("GossipOutReadyRISCV64Conclude", "GossipOutReadyRISCV64Control", "GossipOutReadyRISCV64Restore",
     "GossipOutReadyRISCV64Saved", "GossipOutReadyX86_64Loop",),
    ("GossipOutReadyRISCV64Again", "GossipOutReadyRISCV64Transfer", "GossipOutReadyX86_64Equal",),
    ("GossipOutReadyRISCV64Flags", "GossipOutReadyRISCV64Test",),
    ("GossipOutReadyRISCV64Start",),
    ("GossipOutReadyRISCV64Resume",),
    ("GossipOutReadyRISCV64Enter",),
    ("GossipOutReadyRISCV64Called",),
    ("GossipOutReadyRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.GossipOutReady" then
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
    if len(prior) != 5126:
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
        filename = f"GossipOutReady{isa}Equal"
        prefix = f"Libp2p.GossipOutReady.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="gossip-out-ready-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
