#!/usr/bin/env python3
"""Check the heartbeat fanout maintenance Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/fanout-maintain")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "2bf5928b27af354f2a21822687225e20dfb9105b"
PRIOR_CANDIDATE = "23708c6d8f53f529d9947bed2fc077dd38fb283b"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "CandidatesRISCV64Decode", "CandidatesReference",
     "GSAllocRISCV64Decode", "GSAllocReference", "GSPushFields", "GSPushRISCV64Decode",
     "GSRpcRISCV64Decode", "GSSendSubRISCV64Decode", "GossipOutReadyRISCV64Decode",
     "HeapFreeMetadata", "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique", "IdLessRISCV64Decode",
     "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxFindLayout", "IdxFindRISCV64Decode",
     "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundARM64Memory", "KeepOutboundPlan", "KeepOutboundRISCV64Decode",
     "KeepOutboundReference", "ListOutboundRISCV64Decode", "ListOutboundRISCV64Interleavings",
     "ListOutboundX86_64Steps", "MsPutRISCV64Decode", "MsPutRISCV64Interleavings", "MsPutReference",
     "MsPutX86_64Steps", "MuxRstRISCV64Decode", "MuxRstRISCV64Interleavings", "MuxRstRISCV64RAM",
     "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference",
     "OnStreamCloseX86_64Steps", "PeerConnsRISCV64Decode", "PeerEvictARM64Steps",
     "PeerEvictReference", "PeerEvictX86_64Steps", "PeerReleaseReference", "QEventRISCV64Decode",
     "QEventRISCV64Interleavings", "QFinRISCV64Decode", "QStreamOfRISCV64Decode",
     "QStreamOfRISCV64Interleavings", "RISCV64FFlags", "RandomBelowNumber", "RandomBelowRISCV64Bits",
     "RandomBelowRISCV64Branch", "RandomBelowRISCV64Extra", "RandomBelowRISCV64Jal",
     "RandomBlockRISCV64Bits", "RandomBlockRISCV64Branch", "RandomBlockRISCV64Jal",
     "RandomBlockReference", "ShellLayoutReference", "ShuffleOrder", "ShuffleRISCV64Bits",
     "ShuffleRISCV64Branch", "ShuffleRISCV64Jal",),
    ("BehaviourPenaltyRISCV64Fetch", "CandidatesAddresses", "CandidatesRISCV64Fetch",
     "CandidatesX86_64Effect", "GSAllocRISCV64Fetch", "GSAllocRISCV64Unique", "GSPushRISCV64Fetch",
     "GSPushRISCV64Unique", "GSRpcRISCV64Fetch", "GSSendSubRISCV64Fetch",
     "GossipOutReadyRISCV64Fetch", "HeapFreeFields", "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch",
     "IdxAddARM64Frame", "IdxFindBounds", "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps",
     "IdxFindX86_64Locality", "IdxFindX86_64Segments", "KeepOutboundARM64Ranges",
     "KeepOutboundCursor", "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch",
     "ListOutboundX86_64", "MsPutRISCV64Fetch", "MsPutRISCV64Steps", "MuxRstRISCV64Fetch",
     "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments",
     "PeerConnsRISCV64Steps", "PeerEvictARM64Segments", "PeerEvictX86_64Segments",
     "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch", "RandomBelowRISCV64Decode0",
     "RandomBelowRISCV64Decode1", "RandomBelowRISCV64Decode2", "RandomBlockPack",
     "RandomBlockRISCV64Decode0", "RandomBlockRISCV64Decode1", "RandomBlockRISCV64Decode2",
     "SeenFindReference", "ShellLayoutARM64Steps", "ShuffleDisclosure", "ShuffleRISCV64Decode0",
     "ShuffleRISCV64Decode1", "ShuffleRISCV64Decode2", "ShuffleRISCV64Decode3",),
    ("BehaviourPenaltyRISCV64Retire", "CandidatesX86_64Block0", "CandidatesX86_64Block10",
     "CandidatesX86_64Block20", "CandidatesX86_64Block30", "CandidatesX86_64Block40",
     "CandidatesX86_64Block50", "CandidatesX86_64Block60", "CandidatesX86_64Block70",
     "CandidatesX86_64Block80", "HeapFreeWords", "IdLessRISCV64Boundary", "IdxFindAccess",
     "IdxFindRISCV64RAM", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "KeepOutboundARM64Array",
     "KeepOutboundWalk", "KeepOutboundX86_64Call", "ListOutboundRISCV64Boundary",
     "ListOutboundRISCV64Steps", "MsPutRISCV64RAM", "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps",
     "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready",
     "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "RandomBelowRISCV64Decode",
     "RandomBlockARM64Call", "RandomBlockMaterial", "RandomBlockRISCV64Call",
     "RandomBlockRISCV64Decode", "RandomBlockX86_64Call", "ShuffleRISCV64Decode",),
    ("BehaviourPenaltyRISCV64Scalar", "CandidatesARM64Scalar", "CandidatesRISCV64Boundary",
     "CandidatesX86_64Steps", "FanoutListRISCV64BoardRAM", "GSAllocRISCV64Boundary", "GSAllocWords",
     "GSPushRISCV64Boundary", "GSRpcRISCV64Boundary", "GSSendSubRISCV64Boundary",
     "GossipOutReadyRISCV64Boundary", "HeapFreeRISCV64Boundary", "IdLessRISCV64Support",
     "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "KeepOutboundSearch", "ListOutboundRISCV64",
     "MsPutRISCV64Boundary", "MuxRstRISCV64Support", "OnStreamCloseARM64Frame",
     "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QFinRISCV64Boundary", "QStreamOfRISCV64Support", "RandomBlockGeometry",
     "SeenFindTransport",),
    ("CandidatesARM64ScalarBackoff", "CandidatesARM64ScalarCopy", "CandidatesARM64ScalarEntry",
     "CandidatesARM64ScalarFloor", "CandidatesARM64ScalarNeed", "CandidatesARM64ScalarOutbound",
     "CandidatesARM64ScalarOutput", "CandidatesARM64ScalarPositive", "CandidatesARM64ScalarRefuse",
     "CandidatesARM64ScalarScore", "CandidatesARM64ScalarStream", "CandidatesARM64ScalarThreshold",
     "CandidatesX86_64Segments", "FanoutListRISCV64BoardBoundary", "GSAllocRISCV64Safe", "GSRpcWords",
     "IdxFindRISCV64Locality", "IdxFindX86_64Traverse", "KeepOutboundLoops",
     "KeepOutboundRISCV64Boundary", "MsPutRISCV64Locality", "OnStreamCloseARM64Ready",
     "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop", "RandomBelowRISCV64Fetch",
     "RandomBlockARM64Grants", "RandomBlockBounds", "RandomBlockRISCV64Grants",
     "RandomBlockX86_64Grants", "ShuffleRISCV64Fetch",),
    ("CandidatesARM64Steps", "GSRpcEdits", "GSRpcLimits", "IdxFindRISCV64Path", "IdxFindX86_64Call",
     "KeepOutboundRISCV64Scalar", "KeepOutboundSimulation", "MsPutRISCV64Path",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "RandomBelowARM64Fetch",
     "RandomBelowRISCV64Steps", "RandomBelowX86_64Fetch", "RandomBlockARM64Fetch",
     "RandomBlockARM64Strict", "RandomBlockLocals", "RandomBlockX86_64Steps", "ShuffleARM64Fetch",
     "ShuffleX86_64Fetch",),
    ("CandidatesARM64Segments", "GSSendExtWords", "GSSendSubWords", "IdxFindRISCV64Observations",
     "IdxFindRISCV64Scalar", "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps",
     "KeepOutboundX86_64Ranges", "MsPutRISCV64Observations", "MsPutRISCV64Scalar",
     "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal",
     "RandomBelowARM64Steps", "RandomBelowGeometry", "RandomBelowRISCV64Round",
     "RandomBelowX86_64Steps", "RandomBlockARM64Steps", "RandomBlockRISCV64Fetch",
     "RandomBlockX86_64Prefix",),
    ("GSSendSubSpan", "GossipOutReadyReference", "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access",
     "KeepOutboundX86_64Memory", "MsPutRISCV64Branches", "MsPutRISCV64Ops",
     "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",
     "RandomBelowARM64Round", "RandomBelowFrame", "RandomBelowRISCV64Loop", "RandomBelowX86_64Round",
     "RandomBlockARM64Save", "RandomBlockRISCV64Permissions", "RandomBlockX86_64Jump",),
    ("CandidatesARM64Memory", "CandidatesRISCV64Ops", "CandidatesX86_64Memory",
     "FanoutListRISCV64BoardOps", "GSAllocRISCV64Memory", "GSPushRISCV64Memory", "GSRpcRISCV64Memory",
     "GSSendSubRISCV64Memory", "GossipOutReadyRISCV64Memory", "HeapFreeRISCV64Memory",
     "KeepOutboundRISCV64Memory", "MsPutRISCV64Store", "OnStreamCloseRISCV64Return",
     "PeerEvictX86_64Setup", "QFinRISCV64Ops", "RandomBelowARM64Loop", "RandomBelowStore",
     "RandomBelowX86_64Loop", "RandomBlockARM64Prefix", "RandomBlockRISCV64Save",
     "RandomBlockX86_64Tail", "ShuffleGeometry",),
    ("CandidatesARM64Data", "CandidatesRISCV64Recorded", "CandidatesX86_64Data", "GSAllocRISCV64Ops",
     "GSPushRISCV64Ops", "GSRpcRISCV64Ops", "GSSendSubRISCV64Ops", "GossipOutReadyRISCV64Ops",
     "HeapFreeRISCV64Ops", "KeepOutboundRISCV64BranchOps", "KeepOutboundRISCV64Move",
     "KeepOutboundRISCV64Spill", "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops",
     "RandomBlockARM64Jump", "RandomBlockRISCV64Part0", "RandomBlockRISCV64Part1",
     "RandomBlockRISCV64Part2", "RandomBlockX86_64Verified", "ShuffleSwap",),
    ("CandidatesARM64Flow", "CandidatesRISCV64Control", "CandidatesX86_64Flow",
     "FanoutListRISCV64BoardRecorded", "GSAllocRISCV64Recorded", "GSPushRISCV64Recorded",
     "GSRpcRISCV64Recorded", "GSSendSubRISCV64Recorded", "GossipOutReadyRISCV64Recorded",
     "HeapFreeRISCV64Recorded", "KeepOutboundRISCV64Saved", "MsPutRISCV64Loop",
     "RandomBlockARM64Tail", "RandomBlockRISCV64Jump", "RandomBlockX86_64Equal", "ShuffleRound",),
    ("CandidatesARM64Compare", "CandidatesARM64NewNNaN", "CandidatesARM64NewNeg",
     "CandidatesARM64NewPNaN", "CandidatesARM64NewPos", "CandidatesARM64OldNNaN",
     "CandidatesARM64OldNeg", "CandidatesARM64OldPNaN", "CandidatesARM64OldPos",
     "CandidatesARM64ScanBackoff", "CandidatesARM64ScanCheck", "CandidatesARM64ScanFlag",
     "CandidatesARM64ScanMember", "CandidatesARM64ScanOutbound", "CandidatesARM64ScanRefuse",
     "CandidatesARM64ScanRequire", "CandidatesARM64ScanScore", "CandidatesARM64ScanStart",
     "CandidatesARM64ScanStatus", "CandidatesARM64ScanStream", "CandidatesARM64ScanThreshold",
     "CandidatesARM64ScanTime", "CandidatesX86_64Compare", "CandidatesX86_64NewNNaN",
     "CandidatesX86_64NewNeg", "CandidatesX86_64NewPNaN", "CandidatesX86_64NewPos",
     "CandidatesX86_64OldNNaN", "CandidatesX86_64OldNeg", "CandidatesX86_64OldPNaN",
     "CandidatesX86_64OldPos", "CandidatesX86_64ScanBackoff", "CandidatesX86_64ScanCheck",
     "CandidatesX86_64ScanFlag", "CandidatesX86_64ScanMember", "CandidatesX86_64ScanOutbound",
     "CandidatesX86_64ScanRefuse", "CandidatesX86_64ScanRequire", "CandidatesX86_64ScanScore",
     "CandidatesX86_64ScanStart", "CandidatesX86_64ScanStatus", "CandidatesX86_64ScanStream",
     "CandidatesX86_64ScanThreshold", "CandidatesX86_64ScanTime", "FanoutListRISCV64BoardControl",
     "GSAllocRISCV64Branch", "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar",
     "KeepOutboundRISCV64Data", "MsPutRISCV64Setup", "RandomBelowX86_64Child",
     "RandomBlockARM64Verified", "RandomBlockRISCV64Tail", "ShufflePass",),
    ("CandidatesARM64Advance", "CandidatesARM64Emit", "CandidatesARM64Finish", "CandidatesARM64Keys",
     "CandidatesX86_64Advance", "CandidatesX86_64Emit", "CandidatesX86_64Finish",
     "CandidatesX86_64Keys", "HeapFreeRISCV64Loop", "KeepOutboundRISCV64Restore", "MsPutRISCV64Call",
     "RandomBelowX86_64Grants", "RandomBlockARM64Equal", "RandomBlockRISCV64Verified",
     "ShuffleAccess",),
    ("CandidatesARM64Filter", "CandidatesX86_64Filter", "HeapFreeRISCV64Begin0",
     "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1",
     "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10",
     "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1",
     "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote",
     "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1",
     "KeepOutboundRISCV64Return", "MsPutRISCV64Equal", "RandomBelowARM64Reads",
     "RandomBelowX86_64Start", "RandomBlockRISCV64Equal", "ShuffleARM64Writes", "ShuffleStack",),
    ("CandidatesARM64Scan", "CandidatesX86_64Scan", "GSAllocRISCV64Ready", "HeapFreeRISCV64Walk",
     "KeepOutboundRISCV64Control", "RandomBelowARM64Child", "RandomBelowRISCV64Reads",
     "RandomBelowX86_64Setup", "ShuffleRISCV64Writes",),
    ("CandidatesARM64Cost", "CandidatesX86_64Cost", "GSAllocRISCV64Control", "HeapFreeRISCV64Finish",
     "KeepOutboundRISCV64Branch", "RandomBelowARM64Grants", "RandomBelowRISCV64Child",
     "RandomBelowX86_64Tail",),
    ("CandidatesARM64Equal", "CandidatesX86_64Equal", "GSAllocRISCV64Frame", "HeapFreeRISCV64Safety",
     "KeepOutboundRISCV64LoopState", "RandomBelowARM64Start", "RandomBelowRISCV64Grants",
     "RandomBelowX86_64Covered",),
    ("GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow",
     "GSAllocRISCV64Init", "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split",
     "GSAllocRISCV64Start", "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "HeapFreeRISCV64Equal",
     "KeepOutboundRISCV64CellOps", "KeepOutboundRISCV64Regions", "RandomBelowARM64Setup",
     "RandomBelowRISCV64Start", "RandomBelowX86_64Verified",),
    ("GSAllocRISCV64Equal", "GSPushRISCV64Frame", "KeepOutboundRISCV64CellRAM",
     "KeepOutboundRISCV64Cells", "RandomBelowARM64Tail", "RandomBelowRISCV64Setup",
     "RandomBelowX86_64Equal",),
    ("GSPushRISCV64Finish", "GSPushRISCV64Transfer", "GSRpcRISCV64Frame", "GSRpcRISCV64Unique",
     "KeepOutboundRISCV64CellState", "RandomBelowARM64Covered", "RandomBelowRISCV64Tail",
     "ShuffleX86_64Child", "ShuffleX86_64Unique",),
    ("CandidatesRISCV64Data", "FanoutListRISCV64BoardData", "GSPushRISCV64Nested",
     "GSRpcRISCV64Control", "GSRpcRISCV64Delta", "GSRpcRISCV64Transfer", "RandomBelowARM64Verified",
     "RandomBelowRISCV64Covered", "ShuffleX86_64Grants",),
    ("CandidatesRISCV64Cells", "FanoutListRISCV64BoardCells", "GSPushRISCV64Control",
     "GSRpcRISCV64Byte", "GSRpcRISCV64Spills", "RandomBelowARM64Equal", "RandomBelowRISCV64Verified",
     "ShuffleX86_64Invoke",),
    ("GSPushRISCV64Read", "GSRpcRISCV64Nested", "GSRpcRISCV64Read", "GSRpcRISCV64Shifts",
     "RandomBelowRISCV64Equal", "ShuffleARM64Block", "ShuffleARM64Unique", "ShuffleX86_64Steps",),
    ("GSPushRISCV64Tag", "GSRpcRISCV64Held", "ShuffleARM64Child", "ShuffleRISCV64Block",
     "ShuffleRISCV64Unique", "ShuffleX86_64Test",),
    ("GSPushRISCV64Peer", "GSRpcRISCV64Check", "GSRpcRISCV64Finish", "GSRpcRISCV64Inner",
     "GSRpcRISCV64Key", "GSRpcRISCV64Lengths", "GSRpcRISCV64Outer", "GSRpcRISCV64Reserve",
     "GSRpcRISCV64Start", "ShuffleARM64Grants", "ShuffleRISCV64Child", "ShuffleX86_64Load",),
    ("GSPushRISCV64Size", "GSRpcRISCV64Before", "GSRpcRISCV64Emit", "ShuffleARM64Invoke",
     "ShuffleRISCV64Grants", "ShuffleX86_64Swap",),
    ("GSPushRISCV64Gates", "GSRpcRISCV64Phase", "ShuffleARM64Steps", "ShuffleRISCV64Invoke",
     "ShuffleX86_64Prepare",),
    ("GSPushRISCV64Chunk", "GSPushRISCV64Release", "GSRpcRISCV64Safety", "ShuffleARM64Test",
     "ShuffleRISCV64Steps", "ShuffleX86_64Go",),
    ("GSPushRISCV64Attach", "GSRpcRISCV64Equal", "ShuffleARM64Load", "ShuffleRISCV64Test",
     "ShuffleX86_64Inv",),
    ("GSPushRISCV64Call", "ShuffleARM64Swap", "ShuffleRISCV64Load", "ShuffleX86_64Draw",),
    ("GSPushRISCV64Safety", "ShuffleARM64Prepare", "ShuffleRISCV64Swap", "ShuffleX86_64Pair",),
    ("GSPushRISCV64Equal", "ShuffleARM64Go", "ShuffleRISCV64Prepare", "ShuffleX86_64Loop",),
    ("GSSendSubRISCV64Frame", "GSSendSubRISCV64Unique", "ShuffleARM64Inv", "ShuffleRISCV64Go",
     "ShuffleX86_64Reserve",),
    ("GSSendSubRISCV64Control", "GSSendSubRISCV64Delta", "ShuffleARM64Draw", "ShuffleRISCV64Inv",
     "ShuffleX86_64Begin",),
    ("GSSendSubRISCV64Byte", "GSSendSubRISCV64Spills", "GSSendSubRISCV64Transfer",
     "GossipOutReadyRISCV64Delta", "ShuffleARM64Pair", "ShuffleRISCV64Draw", "ShuffleX86_64Start",),
    ("GSSendSubRISCV64Nested", "GSSendSubRISCV64Shifts", "ShuffleARM64Loop", "ShuffleRISCV64Pair",
     "ShuffleX86_64Finish",),
    ("GSSendSubRISCV64Congruence", "ShuffleARM64Reserve", "ShuffleRISCV64Loop",
     "ShuffleX86_64Verified",),
    ("GSSendSubRISCV64Held", "ShuffleARM64Begin", "ShuffleRISCV64Reserve", "ShuffleX86_64Covered",),
    ("GSSendSubRISCV64ByteRead", "GSSendSubRISCV64Finish", "GSSendSubRISCV64Inner",
     "GSSendSubRISCV64Outer", "GSSendSubRISCV64Resume", "GSSendSubRISCV64Start", "ShuffleARM64Start",
     "ShuffleRISCV64Begin", "ShuffleX86_64Equal",),
    ("GSSendSubRISCV64Check", "GSSendSubRISCV64Emit", "GSSendSubRISCV64Lengths", "ShuffleARM64Finish",
     "ShuffleRISCV64Start",),
    ("GSSendSubRISCV64Before", "GSSendSubRISCV64Fill", "GSSendSubRISCV64Read", "ShuffleARM64Verified",
     "ShuffleRISCV64Finish",),
    ("GSSendSubRISCV64Bound", "GSSendSubRISCV64Write", "ShuffleARM64Covered",
     "ShuffleRISCV64Verified",),
    ("GSSendSubRISCV64Copy", "GSSendSubRISCV64Safety", "ShuffleARM64Equal", "ShuffleRISCV64Covered",),
    ("GSSendSubRISCV64CopyRun", "ShuffleRISCV64Equal",),
    ("GSSendSubRISCV64Options",),
    ("GSSendSubRISCV64Queue",),
    ("GSSendSubRISCV64Send",),
    ("GSSendSubRISCV64Body",),
    ("GSSendSubRISCV64Equal",),
    ("GossipOutReadyRISCV64Frame",),
    ("GossipOutReadyRISCV64Control", "GossipOutReadyRISCV64Saved",),
    ("GossipOutReadyRISCV64Transfer",),
    ("GossipOutReadyRISCV64Flags",),
    ("CandidatesRISCV64Flow", "FanoutListRISCV64BoardFlow",),
    ("CandidatesRISCV64ScanBackoff", "CandidatesRISCV64ScanCheck", "CandidatesRISCV64ScanCmp",
     "CandidatesRISCV64ScanEmit", "CandidatesRISCV64ScanFlag", "CandidatesRISCV64ScanMember",
     "CandidatesRISCV64ScanNewNNaN", "CandidatesRISCV64ScanNewNeg", "CandidatesRISCV64ScanNewPNaN",
     "CandidatesRISCV64ScanNewPos", "CandidatesRISCV64ScanNext", "CandidatesRISCV64ScanOldNNaN",
     "CandidatesRISCV64ScanOldNeg", "CandidatesRISCV64ScanOldPNaN", "CandidatesRISCV64ScanOldPos",
     "CandidatesRISCV64ScanOutbound", "CandidatesRISCV64ScanRefuse", "CandidatesRISCV64ScanRequire",
     "CandidatesRISCV64ScanScore", "CandidatesRISCV64ScanStart", "CandidatesRISCV64ScanStatus",
     "CandidatesRISCV64ScanStream", "CandidatesRISCV64ScanThreshold", "CandidatesRISCV64ScanTime",
     "FanoutListRISCV64BoardScanBackoff", "FanoutListRISCV64BoardScanCheck",
     "FanoutListRISCV64BoardScanCmp", "FanoutListRISCV64BoardScanEmit",
     "FanoutListRISCV64BoardScanFlag", "FanoutListRISCV64BoardScanMember",
     "FanoutListRISCV64BoardScanNewNNaN", "FanoutListRISCV64BoardScanNewNeg",
     "FanoutListRISCV64BoardScanNewPNaN", "FanoutListRISCV64BoardScanNewPos",
     "FanoutListRISCV64BoardScanNext", "FanoutListRISCV64BoardScanOldNNaN",
     "FanoutListRISCV64BoardScanOldNeg", "FanoutListRISCV64BoardScanOldPNaN",
     "FanoutListRISCV64BoardScanOldPos", "FanoutListRISCV64BoardScanOutbound",
     "FanoutListRISCV64BoardScanRefuse", "FanoutListRISCV64BoardScanRequire",
     "FanoutListRISCV64BoardScanScore", "FanoutListRISCV64BoardScanStart",
     "FanoutListRISCV64BoardScanStatus", "FanoutListRISCV64BoardScanStream",
     "FanoutListRISCV64BoardScanThreshold", "FanoutListRISCV64BoardScanTime",),
    ("CandidatesRISCV64Keys", "FanoutListRISCV64BoardKeys",),
    ("CandidatesRISCV64Filter", "FanoutListRISCV64BoardFilter",),
    ("CandidatesRISCV64Scan", "FanoutListRISCV64BoardScan",),
    ("CandidatesRISCV64Cost", "CandidatesRISCV64Done", "FanoutListRISCV64BoardDone",),
    ("CandidatesRISCV64Equal", "FanoutListRISCV64BoardExecute",),
)
EXPECTED = (
    ("Models/BehaviourPenaltyX86_64", "Models/HandleX86_64", "Models/IdxFindRISCV64",
     "Models/KeepOutboundX86_64", "Models/ListOutboundARM64", "Models/ListOutboundX86_64",
     "Models/MplexHeaderX86_64", "Models/MsPutRISCV64", "Models/MuxRstRISCV64",
     "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64", "Models/PeerReleaseRISCV64",
     "Models/QStreamOfRISCV64", "Models/RISCV64FFlags", "Models/TopicTidyRISCV64",
     "Models/VarintGetX86_64", "Models/VarintPutARM64", "Proofs/VarintPutRISCV64Concurrency",
     "Reference/AppStream", "Reference/BehaviourPenalty", "Reference/GsReady", "Reference/Hash",
     "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd", "Reference/KeepOutbound",
     "Reference/McArgs", "Reference/MplexHeader", "Reference/MsPut", "Reference/MuxRst",
     "Reference/PBSize", "Reference/PeerRelease", "Reference/QStreamBind", "Reference/RandomBlock",
     "Reference/SeenArgs", "Reference/ShellEvent", "Reference/ShellLayout", "Reference/SortScore",
     "Reference/TopicTidy", "Reference/VarintGet",),
    ("Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/KeepOutboundARM64",
     "Models/MplexHeaderARM64", "Models/MsPutX86_64", "Models/MuxRstRISCV64RAM",
     "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64", "Models/RandomBlockPack",
     "Models/RandomBlockRISCV64", "Models/RandomBlockX86_64", "Models/VarintGet",
     "Proofs/HandleX86_64Steps", "Proofs/MplexHeader", "Proofs/MplexHeaderRISCV64Concurrency",
     "Proofs/TopicTidyRISCV64Decode", "Proofs/VarintGetReference", "Reference/Candidates",
     "Reference/GSAlloc", "Reference/GSPush", "Reference/IdxFind", "Reference/OnStreamClose",
     "Reference/PeerEvict", "Reference/QStreamOf", "Reference/RandomBelow",
     "Reference/StreamRemoteFin", "Reference/StreamReset", "Requirements/BehaviourPenaltyX86_64",
     "Requirements/HeapFree", "Requirements/IdLessRISCV64", "Requirements/ListOutboundARM64",
     "Requirements/ListOutboundX86_64", "Requirements/SortScore",),
    ("Models/BehaviourPenaltyRISCV64Scalar", "Models/CandidatesARM64", "Models/CandidatesX86_64",
     "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract",
     "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64", "Models/MsPutRISCV64Contract",
     "Models/OnStreamCloseARM64", "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64",
     "Models/PBVarint", "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/RandomBelowARM64", "Models/RandomBelowRISCV64",
     "Models/RandomBelowX86_64", "Models/RandomBlockARM64", "Models/RandomBlockMaterial",
     "Models/RandomBlockRISCV64Call", "Models/RandomBlockX86_64Call", "Proofs/MplexHeaderARM64",
     "Proofs/MplexHeaderRISCV64Execution", "Proofs/MplexHeaderX86_64", "Proofs/TopicTidyRISCV64Steps",
     "Proofs/VarintGetLoop", "Reference/QFin", "Reference/SeenFind", "Reference/Shuffle",
     "Requirements/BehaviourPenaltyX86_64Equal", "Requirements/Candidates", "Requirements/GSAlloc",
     "Requirements/GSPush", "Requirements/KeepOutboundARM64", "Requirements/KeepOutboundRISCV64",
     "Requirements/KeepOutboundX86_64", "Requirements/MuxRstRISCV64", "Requirements/QStreamOfRISCV64",
     "Requirements/StreamRemoteFin", "Requirements/StreamReset",),
    ("Models/CandidatesRISCV64", "Models/GSAllocRISCV64", "Models/GSPushRISCV64",
     "Models/HeapFreeRISCV64", "Models/HeapFreeX86_64", "Models/IdxFindRISCV64Schedule",
     "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule", "Models/MuxRstRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64", "Models/QFinRISCV64",
     "Models/QStreamOfRISCV64Schedule", "Models/RandomBlockARM64Call", "Models/RandomBlockGeometry",
     "Models/ShuffleARM64", "Models/ShuffleRISCV64", "Models/ShuffleX86_64", "Proofs/VarintGetX86_64",
     "Reference/FanoutMaintain", "Reference/PBVarint", "Requirements/KeepOutboundARM64Entry",
     "Requirements/KeepOutboundRISCV64Access", "Requirements/KeepOutboundX86_64Entry",
     "Requirements/MplexHeaderRISCV64Equal", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal", "Requirements/QFinNotify",),
    ("Models/CandidatesARM64Contract", "Models/CandidatesX86_64Contract",
     "Models/FanoutMaintainRISCV64", "Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Models/RandomBlockARM64Entry", "Models/RandomBlockBounds",
     "Models/RandomBlockRISCV64Entry", "Models/RandomBlockX86_64Entry",
     "Proofs/VarintGetX86_64Replay", "Reference/PBHead", "Requirements/FanoutMaintain",
     "Requirements/IdxFindX86_64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/QFin",),
    ("Models/CandidatesARM64Trace", "Models/CandidatesRISCV64Contract",
     "Models/CandidatesX86_64Trace", "Models/FanoutMaintainARM64", "Models/FanoutMaintainX86_64",
     "Models/HeapFreeRISCV64Path", "Models/RandomBelowGeometry", "Models/RandomBlockARM64Trace",
     "Models/RandomBlockRISCV64Trace", "Models/RandomBlockX86_64Trace", "Models/StreamResetX86_64",
     "Proofs/VarintGetX86_64Terminal", "Reference/GSRpc",),
    ("Models/CandidatesARM64Route", "Models/CandidatesRISCV64Trace", "Models/CandidatesX86_64Route",
     "Models/FanoutListRISCV64Board", "Models/FanoutMaintainARM64Contract",
     "Models/GSAllocRISCV64Contract", "Models/GSPushRISCV64Contract", "Models/GSRpcRISCV64",
     "Models/QFinNotifyRISCV64Contract", "Models/RandomBelowBounds", "Models/ShuffleGeometry",
     "Models/StreamResetX86_64Contract", "Proofs/VarintGetX86_64Payload", "Reference/GSSendExt",
     "Reference/GSSendSub", "Requirements/GSRpc", "Requirements/HeapFreeRISCV64Equal",
     "Requirements/RandomBlockARM64Equal", "Requirements/RandomBlockRISCV64Equal",
     "Requirements/RandomBlockX86_64Equal",),
    ("Models/CandidatesRISCV64Route", "Models/FanoutMaintainX86_64Contract",
     "Models/GSRpcRISCV64Contract", "Models/GSSendExtRISCV64", "Models/GSSendSubRISCV64",
     "Models/QFinRISCV64Contract", "Models/RandomBelowARM64Trace", "Models/RandomBelowRISCV64Trace",
     "Models/RandomBelowX86_64Trace", "Models/ShuffleBounds", "Reference/GossipOutReady",
     "Requirements/CandidatesARM64Equal", "Requirements/CandidatesX86_64Equal",
     "Requirements/GSAllocRISCV64Equal", "Requirements/GSPushRISCV64Equal", "Requirements/GSSendExt",
     "Requirements/GSSendSub",),
    ("Models/GSSendExtRISCV64Contract", "Models/GSSendSubRISCV64Contract",
     "Models/GossipOutReadyRISCV64", "Models/RandomBelowARM64Entry", "Models/RandomBelowRISCV64Entry",
     "Models/RandomBelowX86_64Entry", "Requirements/CandidatesRISCV64Equal",
     "Requirements/GSRpcRISCV64Equal", "Requirements/GossipOutReady",),
    ("Requirements/GSSendExtRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",
     "Requirements/RandomBelowARM64Equal", "Requirements/RandomBelowRISCV64Equal",
     "Requirements/RandomBelowX86_64Equal",),
    ("Models/GossipOutReadyRISCV64Contract", "Models/ShuffleARM64Trace", "Models/ShuffleRISCV64Trace",
     "Models/ShuffleX86_64Trace",),
    ("Models/ShuffleARM64Entry", "Models/ShuffleRISCV64Entry", "Models/ShuffleX86_64Entry",),
    ("Models/ShuffleARM64Call", "Models/ShuffleRISCV64Call", "Models/ShuffleX86_64Call",),
    ("Models/ShuffleARM64Loop", "Models/ShuffleRISCV64Loop", "Models/ShuffleX86_64Loop",),
    ("Requirements/ShuffleARM64Equal", "Requirements/ShuffleRISCV64Equal",
     "Requirements/ShuffleX86_64Equal",),
    ("Models/FanoutMaintainARM64Entry", "Models/FanoutMaintainRISCV64Entry",
     "Models/FanoutMaintainX86_64Entry",),
    ("Models/FanoutMaintainARM64Trace", "Models/FanoutMaintainRISCV64Trace",
     "Models/FanoutMaintainX86_64Trace",),
    ("Models/FanoutMaintainARM64Calls", "Models/FanoutMaintainRISCV64Calls",
     "Models/FanoutMaintainX86_64Calls",),
    ("Models/FanoutMaintainARM64Permute", "Models/FanoutMaintainRISCV64Permute",
     "Models/FanoutMaintainX86_64Permute",),
    ("Requirements/FanoutMaintainARM64Closing", "Requirements/FanoutMaintainRISCV64Closing",
     "Requirements/FanoutMaintainX86_64Closing",),
    ("Requirements/FanoutMaintainARM64Execution", "Requirements/FanoutMaintainRISCV64Execution",
     "Requirements/FanoutMaintainX86_64Execution",),
    ("Requirements/FanoutMaintainARM64Equal", "Requirements/FanoutMaintainRISCV64Equal",
     "Requirements/FanoutMaintainX86_64Equal",),
)
SUBMISSION = (
    ("FanoutMaintainARM64Steps", "FanoutMaintainOrder", "FanoutMaintainRISCV64Steps",
     "FanoutMaintainX86_64Effects",),
    ("FanoutMaintainARM64Segments", "FanoutMaintainGeometry", "FanoutMaintainRISCV64Fetch",
     "FanoutMaintainX86_64Steps",),
    ("FanoutMaintainMark", "FanoutMaintainRISCV64Boundary", "FanoutMaintainX86_64Segments",),
    ("FanoutMaintainDraw", "FanoutMaintainRISCV64Memory",),
    ("FanoutMaintainFrame", "FanoutMaintainRISCV64Ops",),
    ("FanoutMaintainPhases", "FanoutMaintainRISCV64Recorded",),
    ("FanoutMaintainRISCV64Branch", "FanoutMaintainTransport",),
    ("FanoutMaintainBuffers", "FanoutMaintainRISCV64Flow",),
    ("FanoutMaintainARM64View", "FanoutMaintainRISCV64View", "FanoutMaintainRebuild",
     "FanoutMaintainX86_64View",),
    ("FanoutMaintainARM64Slots", "FanoutMaintainPending", "FanoutMaintainRISCV64Bridge",
     "FanoutMaintainRISCV64Slots", "FanoutMaintainX86_64Slots",),
    ("FanoutMaintainARM64Begin", "FanoutMaintainChange", "FanoutMaintainRISCV64Begin",
     "FanoutMaintainX86_64Begin",),
    ("FanoutMaintainARM64Scan", "FanoutMaintainExpired", "FanoutMaintainRISCV64Jump",
     "FanoutMaintainRISCV64Scan", "FanoutMaintainX86_64Scan",),
    ("FanoutMaintainARM64Setup", "FanoutMaintainRISCV64Setup", "FanoutMaintainX86_64Setup",),
    ("FanoutMaintainARM64Invoke", "FanoutMaintainRISCV64Invoke", "FanoutMaintainX86_64Invoke",),
    ("FanoutMaintainARM64Select", "FanoutMaintainRISCV64Select", "FanoutMaintainX86_64Select",),
    ("FanoutMaintainARM64Resume", "FanoutMaintainRISCV64Resume", "FanoutMaintainX86_64Resume",),
    ("FanoutMaintainARM64Address", "FanoutMaintainRISCV64Address", "FanoutMaintainX86_64Address",),
    ("FanoutMaintainARM64Keep", "FanoutMaintainARM64Visit", "FanoutMaintainRISCV64Keep",
     "FanoutMaintainRISCV64Visit", "FanoutMaintainX86_64Keep", "FanoutMaintainX86_64Visit",),
    ("FanoutMaintainARM64Full", "FanoutMaintainARM64Stop", "FanoutMaintainRISCV64Full",
     "FanoutMaintainRISCV64Stop", "FanoutMaintainX86_64Full", "FanoutMaintainX86_64Stop",),
    ("FanoutMaintainARM64Enter", "FanoutMaintainARM64Reset", "FanoutMaintainARM64Restore",
     "FanoutMaintainRISCV64Enter", "FanoutMaintainRISCV64Reset", "FanoutMaintainRISCV64Restore",
     "FanoutMaintainX86_64Enter", "FanoutMaintainX86_64Reset", "FanoutMaintainX86_64Restore",),
    ("FanoutMaintainARM64Active", "FanoutMaintainARM64Clear", "FanoutMaintainARM64Unique",
     "FanoutMaintainRISCV64Active", "FanoutMaintainRISCV64Clear", "FanoutMaintainRISCV64Unique",
     "FanoutMaintainX86_64Active", "FanoutMaintainX86_64Clear", "FanoutMaintainX86_64Unique",),
    ("FanoutMaintainARM64Expire", "FanoutMaintainARM64Rewind", "FanoutMaintainRISCV64Expire",
     "FanoutMaintainRISCV64Rewind", "FanoutMaintainX86_64Expire", "FanoutMaintainX86_64Rewind",),
    ("FanoutMaintainARM64Capacity", "FanoutMaintainRISCV64Capacity", "FanoutMaintainX86_64Capacity",),
    ("FanoutMaintainARM64Choose", "FanoutMaintainRISCV64Choose", "FanoutMaintainX86_64Choose",),
    ("FanoutMaintainARM64Verified", "FanoutMaintainRISCV64Verified", "FanoutMaintainX86_64Verified",),
    ("FanoutMaintainARM64Bounds", "FanoutMaintainRISCV64Bounds", "FanoutMaintainX86_64Bounds",),
    ("FanoutMaintainARM64Public", "FanoutMaintainRISCV64Public", "FanoutMaintainX86_64Public",),
    ("FanoutMaintainARM64Equal", "FanoutMaintainRISCV64Equal", "FanoutMaintainX86_64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.FanoutMaintain" then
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
    if len(prior) != 10665:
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
        filename = f"FanoutMaintain{isa}Equal"
        prefix = f"Libp2p.FanoutMaintain.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="fanout-maintain-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
