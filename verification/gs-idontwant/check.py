#!/usr/bin/env python3
"""Check the IDONTWANT fanout Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/gs-idontwant")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "e806c78f71a327f35919fb1e0d7744db55c12faf"
PRIOR_CANDIDATE = "28083a56caa73eb7dd8674d0c2f86d841f6c4126"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "CandidatesReference", "GSAllocARM64Steps",
     "GSAllocRISCV64Decode", "GSAllocReference", "GSPushARM64Steps", "GSPushFields",
     "GSPushRISCV64Decode", "GSRpcARM64Steps", "GSRpcRISCV64Decode", "GSSendIdsARM64Steps",
     "GSSendIdsRISCV64Decode", "GSSendSubRISCV64Decode", "GossipOutReadyRISCV64Decode",
     "HeapAllocReference", "HeapFreeARM64Steps", "HeapFreeMetadata", "HeapFreeRISCV64Decode",
     "HeapFreeRISCV64Unique", "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps",
     "IdxAddReduction", "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings",
     "IdxFindReference", "IdxFindX86_64Steps", "KeepOutboundPlan", "KeepOutboundRISCV64Decode",
     "KeepOutboundReference", "ListOutboundRISCV64Decode", "ListOutboundX86_64Steps",
     "MsPutRISCV64Decode", "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps",
     "MuxRstRISCV64Decode", "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings",
     "OnStreamCloseReference", "OnStreamCloseX86_64Steps", "PeerConnsRISCV64Decode",
     "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps", "PeerOtherX86_64Steps",
     "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QFinRISCV64Decode",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "ShellLayoutReference", "StreamResetARM64Steps", "StreamResetRISCV64Decode",),
    ("BehaviourPenaltyRISCV64Fetch", "CandidatesAddresses", "CandidatesX86_64Effect",
     "GSAllocARM64Segments", "GSAllocRISCV64Fetch", "GSAllocRISCV64Unique", "GSAllocX86_64Effects",
     "GSPushARM64Segments", "GSPushRISCV64Fetch", "GSPushRISCV64Unique", "GSPushX86_64Effects",
     "GSRpcARM64Segments", "GSRpcRISCV64Fetch", "GSRpcX86_64Effects", "GSSendIdsARM64Segments",
     "GSSendIdsRISCV64Fetch", "GSSendIdsX86_64Effects", "GSSendSubRISCV64Fetch",
     "GossipOutReadyRISCV64Fetch", "HeapAllocX86_64Effects", "HeapFreeARM64Segments",
     "HeapFreeFields", "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame",
     "IdxDelReference", "IdxDelX86_64Effects", "IdxFindBounds", "IdxFindRISCV64Fetch",
     "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments", "KeepOutboundCursor",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "ListOutboundX86_64",
     "McSentX86_64Steps", "MsPutRISCV64Fetch", "MsPutRISCV64Steps", "MuxRstRISCV64Fetch",
     "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments",
     "PeerConnsRISCV64Steps", "PeerEvictARM64Segments", "PeerEvictX86_64Segments",
     "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenFindReference",
     "ShellLayoutARM64Steps", "StreamQueueX86_64Effects", "StreamResetARM64Segments",
     "StreamResetRISCV64Fetch", "StreamResetRISCV64Unique",),
    ("BehaviourPenaltyRISCV64Retire", "CandidatesX86_64Block0", "CandidatesX86_64Block10",
     "CandidatesX86_64Block20", "CandidatesX86_64Block30", "CandidatesX86_64Block40",
     "CandidatesX86_64Block50", "CandidatesX86_64Block60", "CandidatesX86_64Block70",
     "CandidatesX86_64Block80", "GSAllocX86_64Part0", "GSAllocX86_64Part1", "GSAllocX86_64Part2",
     "GSPushX86_64Steps", "GSRpcX86_64Count", "GSRpcX86_64Inner", "GSRpcX86_64Outer",
     "GSSendIdsX86_64Count", "GSSendIdsX86_64Inner", "GSSendIdsX86_64Outer", "HeapAllocX86_64Part0",
     "HeapAllocX86_64Part1", "HeapAllocX86_64Part2", "HeapFreeWords", "HeapFreeX86_64Effect",
     "IdLessRISCV64Boundary", "IdxDelBounds", "IdxDelX86_64Part0", "IdxDelX86_64Part1",
     "IdxDelX86_64Part2", "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop",
     "IdxFindX86_64Schedule", "KeepOutboundWalk", "KeepOutboundX86_64Call",
     "ListOutboundRISCV64Steps", "MsPutRISCV64RAM", "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps",
     "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready",
     "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "StreamQueueX86_64Steps",),
    ("CandidatesX86_64Steps", "GSAllocRISCV64Boundary", "GSAllocWords", "GSAllocX86_64Steps",
     "GSPushRISCV64Boundary", "GSPushX86_64Segments", "GSRpcRISCV64Boundary", "GSRpcX86_64Steps",
     "GSSendIdsRISCV64Boundary", "GSSendIdsX86_64Steps", "GSSendSubRISCV64Boundary",
     "GossipOutReadyRISCV64Boundary", "HeapAllocWords", "HeapAllocX86_64Steps",
     "HeapFreeRISCV64Boundary", "HeapFreeX86_64Steps0", "HeapFreeX86_64Steps1",
     "HeapFreeX86_64Steps2", "IdLessRISCV64Support", "IdxDelX86_64Length", "IdxDelX86_64Steps",
     "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "KeepOutboundSearch", "MsPutRISCV64Boundary",
     "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame",
     "PeerReleaseARM64Schedule", "QEventRISCV64Support", "QFinRISCV64Boundary",
     "QStreamOfRISCV64Support", "SeenFindTransport", "StreamQueueX86_64Segments", "StreamResetFields",
     "StreamResetRISCV64Boundary",),
    ("CandidatesX86_64Segments", "GSAllocRISCV64Safe", "GSAllocX86_64Segments", "GSRpcWords",
     "GSRpcX86_64Segments", "GSSendIdsX86_64Segments", "HeapAllocX86_64Segments",
     "HeapFreeX86_64Steps", "IdxDelX86_64Segments", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse",
     "KeepOutboundLoops", "KeepOutboundRISCV64Boundary", "MsPutRISCV64Locality",
     "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop",
     "StreamQueueReference", "StreamResetView",),
    ("GSRpcEdits", "GSRpcLimits", "HeapFreeX86_64Segments", "IdxFindRISCV64Path", "IdxFindX86_64Call",
     "KeepOutboundRISCV64Scalar", "KeepOutboundSimulation", "MsPutRISCV64Path",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "StreamResetTrailer",),
    ("GSSendExtWords", "GSSendIdsWords", "GSSendSubWords", "IdxFindRISCV64Observations",
     "IdxFindRISCV64Scalar", "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps",
     "KeepOutboundX86_64Ranges", "MsPutRISCV64Observations", "MsPutRISCV64Scalar",
     "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal",),
    ("GSSendIdsSpan", "GSSendSubSpan", "GossipOutReadyReference", "IdxFindRISCV64Ops",
     "KeepOutboundRISCV64Access", "KeepOutboundX86_64Memory", "MsPutRISCV64Branches",
     "MsPutRISCV64Ops", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",),
    ("CandidatesX86_64Memory", "GSAllocARM64Memory", "GSAllocRISCV64Memory", "GSPushRISCV64Memory",
     "GSRpcRISCV64Memory", "GSSendIdsRISCV64Memory", "GSSendIdsSlices", "GSSendSubRISCV64Memory",
     "GossipOutReadyRISCV64Memory", "HeapFreeARM64Memory", "HeapFreeRISCV64Memory",
     "IdxDelX86_64Memory", "KeepOutboundRISCV64Memory", "MsPutRISCV64Store",
     "OnStreamCloseRISCV64Return", "PeerEvictX86_64Setup", "QFinRISCV64Ops",
     "StreamResetRISCV64Memory",),
    ("CandidatesX86_64Data", "GSAllocARM64Back", "GSAllocARM64Safe", "GSAllocRISCV64Ops",
     "GSAllocX86_64Memory", "GSPushRISCV64Ops", "GSRpcRISCV64Ops", "GSSendIdsPacking",
     "GSSendIdsRISCV64Ops", "GSSendSubRISCV64Ops", "GossipOutReadyRISCV64Ops",
     "HeapAllocX86_64Memory", "HeapFreeARM64ABI", "HeapFreeARM64Entry", "HeapFreeARM64Flags",
     "HeapFreeARM64Probe", "HeapFreeARM64Top", "HeapFreeRISCV64Ops", "HeapFreeX86_64Memory",
     "IdxDelX86_64Frame", "KeepOutboundRISCV64BranchOps", "MsPutRISCV64Return",
     "OnStreamCloseRISCV64Ops", "StreamResetRISCV64Ops",),
    ("CandidatesX86_64Flow", "GSAllocARM64Advance", "GSAllocARM64Exhausted", "GSAllocARM64Finish",
     "GSAllocARM64Grow", "GSAllocARM64Init", "GSAllocARM64Ready", "GSAllocARM64Split",
     "GSAllocARM64Start", "GSAllocARM64Take", "GSAllocARM64TakeNext", "GSAllocARM64Toolarge",
     "GSAllocRISCV64Recorded", "GSAllocX86_64Back", "GSAllocX86_64Safe", "GSPushRISCV64Recorded",
     "GSRpcRISCV64Recorded", "GSSendIdsRISCV64Recorded", "GSSendSubRISCV64Recorded",
     "GossipOutReadyRISCV64Recorded", "HeapFreeARM64Detach00", "HeapFreeARM64Detach01",
     "HeapFreeARM64Detach10", "HeapFreeARM64Detach11", "HeapFreeARM64Insert0", "HeapFreeARM64Insert1",
     "HeapFreeARM64Setup", "HeapFreeRISCV64Recorded", "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1",
     "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1", "HeapFreeX86_64Leave", "HeapFreeX86_64Parts",
     "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1", "HeapFreeX86_64Setup", "HeapFreeX86_64Top0",
     "HeapFreeX86_64Top1", "IdxDelX86_64Init", "IdxDelX86_64Rounds", "MsPutRISCV64Loop",
     "StreamResetRISCV64Recorded",),
    ("GSAllocARM64Equal", "GSAllocRISCV64Branch", "GSAllocX86_64Advance", "GSAllocX86_64Exhausted",
     "GSAllocX86_64Finish", "GSAllocX86_64Grow", "GSAllocX86_64Init", "GSAllocX86_64Ready",
     "GSAllocX86_64Split", "GSAllocX86_64Start", "GSAllocX86_64Take", "GSAllocX86_64TakeNext",
     "GSAllocX86_64Toolarge", "HeapFreeARM64Walk", "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar",
     "HeapFreeX86_64Detach00", "HeapFreeX86_64Detach01", "HeapFreeX86_64Detach10",
     "HeapFreeX86_64Detach11", "HeapFreeX86_64Promote", "IdxDelX86_64Bytes", "MsPutRISCV64Setup",
     "StreamResetRISCV64Branch",),
    ("GSAllocX86_64Equal", "GSRpcARM64Memory", "HeapFreeARM64Equal", "HeapFreeRISCV64Loop",
     "HeapFreeX86_64Walk", "IdxDelX86_64Hash", "MsPutRISCV64Call",),
    ("GSPushARM64Memory", "GSRpcARM64Read", "GSRpcX86_64Memory", "HeapFreeRISCV64Begin0",
     "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1",
     "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10",
     "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1",
     "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote",
     "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1", "HeapFreeX86_64Equal",
     "IdxDelX86_64Start", "MsPutRISCV64Equal", "StreamResetARM64Memory",),
    ("GSAllocRISCV64Ready", "GSPushARM64Setup", "GSPushX86_64Memory", "GSRpcARM64Init",
     "GSRpcX86_64Read", "HeapFreeRISCV64Walk", "IdxDelX86_64Probe", "StreamResetARM64Setup",),
    ("GSAllocRISCV64Control", "GSPushARM64Call", "GSPushX86_64Setup", "GSRpcARM64Lengths",
     "GSRpcX86_64Init", "HeapFreeRISCV64Finish", "IdxDelX86_64Occupied",),
    ("GSAllocRISCV64Frame", "GSPushARM64Restore", "GSPushX86_64Call", "GSRpcARM64Before",
     "GSRpcX86_64Lengths", "HeapFreeRISCV64Safety", "IdxDelX86_64Finish", "IdxDelX86_64Jumps",),
    ("GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow",
     "GSAllocRISCV64Init", "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split",
     "GSAllocRISCV64Start", "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "GSPushARM64Probe",
     "GSPushX86_64Restore", "GSRpcARM64Call", "GSRpcX86_64Before", "HeapFreeRISCV64Equal",
     "IdxDelX86_64Advance",),
    ("GSAllocRISCV64Equal", "GSPushARM64Tag", "GSPushRISCV64Frame", "GSPushX86_64Probe",
     "GSRpcARM64Resume", "GSRpcX86_64Call", "IdxDelX86_64Move", "StreamResetRISCV64Frame",),
    ("GSPushARM64Peer", "GSPushRISCV64Finish", "GSPushRISCV64Transfer", "GSPushX86_64Tag",
     "GSRpcARM64Check", "GSRpcRISCV64Frame", "GSRpcRISCV64Unique", "GSRpcX86_64Resume",
     "IdxDelX86_64Sides", "StreamResetRISCV64Setup",),
    ("GSPushARM64Size", "GSPushRISCV64Nested", "GSPushX86_64Peer", "GSRpcARM64Bytes",
     "GSRpcRISCV64Control", "GSRpcRISCV64Delta", "GSRpcRISCV64Transfer", "GSRpcX86_64Check",
     "IdxDelX86_64Choose", "StreamResetRISCV64Transfer",),
    ("GSPushARM64Gates", "GSPushRISCV64Control", "GSPushX86_64Size", "GSRpcARM64Emit",
     "GSRpcRISCV64Byte", "GSRpcRISCV64Spills", "GSRpcX86_64Bytes", "IdxDelX86_64Traverse",
     "StreamResetRISCV64Test",),
    ("GSPushARM64Release", "GSPushRISCV64Read", "GSPushX86_64Gates", "GSRpcARM64Key",
     "GSRpcRISCV64Nested", "GSRpcRISCV64Read", "GSRpcRISCV64Shifts", "GSRpcX86_64Emit",
     "IdxDelX86_64Verify", "StreamResetRISCV64Enter", "StreamResetRISCV64Finish",),
    ("GSPushARM64Chunk", "GSPushRISCV64Tag", "GSPushX86_64Release", "GSRpcARM64Phase",
     "GSRpcRISCV64Held", "GSRpcX86_64Key", "IdxDelX86_64Equal", "StreamResetRISCV64Nested",
     "StreamResetRISCV64Trailer",),
    ("GSPushARM64Attach", "GSPushRISCV64Peer", "GSPushX86_64Chunk", "GSRpcARM64Restore",
     "GSRpcRISCV64Check", "GSRpcRISCV64Finish", "GSRpcRISCV64Inner", "GSRpcRISCV64Key",
     "GSRpcRISCV64Lengths", "GSRpcRISCV64Outer", "GSRpcRISCV64Reserve", "GSRpcRISCV64Start",
     "GSRpcX86_64Phase", "StreamQueueX86_64Memory", "StreamResetRISCV64Call",
     "StreamResetRISCV64Exit",),
    ("GSPushARM64Equal", "GSPushRISCV64Size", "GSPushX86_64Attach", "GSRpcARM64Equal",
     "GSRpcRISCV64Before", "GSRpcRISCV64Emit", "GSRpcX86_64Restore", "StreamResetRISCV64Equal",),
    ("GSPushRISCV64Gates", "GSPushX86_64Equal", "GSRpcRISCV64Phase", "GSRpcX86_64Equal",
     "GSSendIdsARM64Memory",),
    ("GSPushRISCV64Chunk", "GSPushRISCV64Release", "GSRpcRISCV64Safety", "GSSendIdsARM64Init",
     "GSSendIdsX86_64Memory",),
    ("GSPushRISCV64Attach", "GSRpcRISCV64Equal", "GSSendIdsARM64Call", "GSSendIdsARM64Lengths",
     "GSSendIdsX86_64Init",),
    ("GSPushRISCV64Call", "GSSendIdsARM64Begin", "GSSendIdsARM64Reserve", "GSSendIdsX86_64Call",
     "GSSendIdsX86_64Lengths",),
    ("GSPushRISCV64Safety", "GSSendIdsARM64Measure", "GSSendIdsARM64Read", "GSSendIdsX86_64Begin",
     "GSSendIdsX86_64Reserve",),
    ("GSPushRISCV64Equal", "GSSendIdsARM64Before", "GSSendIdsARM64Check", "GSSendIdsX86_64Measure",
     "GSSendIdsX86_64Read",),
    ("GSSendIdsARM64Fill", "GSSendIdsRISCV64Frame", "GSSendIdsRISCV64Unique", "GSSendIdsX86_64Before",
     "GSSendIdsX86_64Check", "GSSendSubRISCV64Frame", "GSSendSubRISCV64Unique",),
    ("GSSendIdsARM64Bytes", "GSSendIdsARM64Trace", "GSSendIdsRISCV64Control", "GSSendIdsRISCV64Delta",
     "GSSendIdsX86_64Fill", "GSSendSubRISCV64Control", "GSSendSubRISCV64Delta",),
    ("GSSendIdsARM64Emit", "GSSendIdsARM64Resume", "GSSendIdsRISCV64Byte", "GSSendIdsRISCV64Spills",
     "GSSendIdsRISCV64Transfer", "GSSendIdsX86_64Bytes", "GSSendIdsX86_64Trace",
     "GSSendSubRISCV64Byte", "GSSendSubRISCV64Spills", "GSSendSubRISCV64Transfer",
     "GossipOutReadyRISCV64Delta",),
    ("GSSendIdsARM64Targets", "GSSendIdsRISCV64Nested", "GSSendIdsRISCV64Shifts",
     "GSSendIdsX86_64Emit", "GSSendIdsX86_64Resume", "GSSendSubRISCV64Nested",
     "GSSendSubRISCV64Shifts",),
    ("GSSendIdsARM64Copy", "GSSendIdsRISCV64Congruence", "GSSendIdsX86_64Targets",
     "GSSendSubRISCV64Congruence",),
    ("GSSendIdsARM64CopyRun", "GSSendIdsRISCV64Held", "GSSendIdsX86_64Copy", "GSSendSubRISCV64Held",),
    ("GSSendIdsARM64Fields", "GSSendIdsRISCV64ByteRead", "GSSendIdsRISCV64Finish",
     "GSSendIdsRISCV64Outer", "GSSendIdsRISCV64Resume", "GSSendIdsRISCV64Start",
     "GSSendIdsX86_64CopyRun", "GSSendSubRISCV64ByteRead", "GSSendSubRISCV64Finish",
     "GSSendSubRISCV64Inner", "GSSendSubRISCV64Outer", "GSSendSubRISCV64Resume",
     "GSSendSubRISCV64Start",),
    ("GSSendIdsARM64Write", "GSSendIdsRISCV64Check", "GSSendIdsRISCV64Emit",
     "GSSendIdsRISCV64Lengths", "GSSendIdsX86_64Fields", "GSSendSubRISCV64Check",
     "GSSendSubRISCV64Emit", "GSSendSubRISCV64Lengths",),
    ("GSSendIdsARM64Parts", "GSSendIdsRISCV64Fill", "GSSendIdsRISCV64Measure", "GSSendIdsX86_64Write",
     "GSSendSubRISCV64Before", "GSSendSubRISCV64Fill", "GSSendSubRISCV64Read",),
    ("GSSendIdsARM64Queue", "GSSendIdsRISCV64Before", "GSSendIdsRISCV64Bound", "GSSendIdsRISCV64Copy",
     "GSSendIdsRISCV64Read", "GSSendIdsX86_64Parts", "GSSendSubRISCV64Bound", "GSSendSubRISCV64Write",),
    ("GSSendIdsARM64Send", "GSSendIdsRISCV64CopyRun", "GSSendIdsRISCV64Safety",
     "GSSendIdsX86_64Queue", "GSSendSubRISCV64Copy", "GSSendSubRISCV64Safety",),
    ("GSSendIdsARM64Body", "GSSendIdsRISCV64Write", "GSSendIdsX86_64Send", "GSSendSubRISCV64CopyRun",),
    ("GSSendIdsARM64Restore", "GSSendIdsRISCV64Parts", "GSSendIdsX86_64Body",
     "GSSendSubRISCV64Options",),
    ("GSSendIdsARM64Equal", "GSSendIdsRISCV64Queue", "GSSendIdsX86_64Restore",
     "GSSendSubRISCV64Queue",),
    ("GSSendIdsRISCV64Send", "GSSendIdsX86_64Equal", "GSSendSubRISCV64Send",),
    ("GSSendIdsRISCV64Body", "GSSendSubRISCV64Body",),
    ("GSSendIdsRISCV64Equal", "GSSendSubRISCV64Equal",),
    ("GossipOutReadyRISCV64Frame",),
    ("GossipOutReadyRISCV64Control", "GossipOutReadyRISCV64Saved",),
    ("GossipOutReadyRISCV64Transfer",),
    ("GossipOutReadyRISCV64Flags",),
)
EXPECTED = (
    ("Models/HandleX86_64", "Models/IdxFindRISCV64", "Models/KeepOutboundX86_64",
     "Models/ListOutboundX86_64", "Models/MplexHeaderX86_64", "Models/MsPutRISCV64",
     "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64",
     "Models/PeerReleaseRISCV64", "Models/QStreamOfRISCV64", "Models/RISCV64FFlags",
     "Models/TopicTidyRISCV64", "Models/VarintGetX86_64", "Models/VarintPutARM64",
     "Reference/AppStream", "Reference/GsReady", "Reference/Hash", "Reference/HeapFree",
     "Reference/IdLess", "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs",
     "Reference/McSent", "Reference/MplexHeader", "Reference/MsPut", "Reference/MuxRst",
     "Reference/PBSize", "Reference/PartialFlags", "Reference/PeerOther", "Reference/PeerRelease",
     "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellEvent", "Reference/ShellLayout",
     "Reference/SortScore", "Reference/TopicAt", "Reference/TopicTidy", "Reference/VarintGet",),
    ("Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/McSentX86_64",
     "Models/MplexHeaderARM64", "Models/MsPutX86_64", "Models/MuxRstRISCV64RAM",
     "Models/PeerOtherX86_64", "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64",
     "Models/VarintGet", "Proofs/HandleX86_64Steps", "Proofs/MplexHeader",
     "Proofs/TopicTidyRISCV64Decode", "Proofs/VarintGetReference", "Reference/Candidates",
     "Reference/GSAlloc", "Reference/GSPush", "Reference/HeapAlloc", "Reference/IdxFind",
     "Reference/OnStreamClose", "Reference/PeerEvict", "Reference/QStreamOf",
     "Reference/SendsPartial", "Reference/StreamRemoteFin", "Reference/StreamReset",
     "Reference/TopicFind", "Requirements/HeapFree", "Requirements/IdLessRISCV64",
     "Requirements/ListOutboundX86_64", "Requirements/SortScore",),
    ("Models/CandidatesX86_64", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64",
     "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/TopicFindX86_64", "Proofs/MplexHeaderX86_64",
     "Proofs/TopicTidyRISCV64Steps", "Proofs/VarintGetLoop", "Reference/IdxDel", "Reference/QFin",
     "Reference/SeenFind", "Reference/StreamQueue", "Requirements/Candidates", "Requirements/GSAlloc",
     "Requirements/GSPush", "Requirements/HeapAlloc", "Requirements/KeepOutboundRISCV64",
     "Requirements/KeepOutboundX86_64", "Requirements/MuxRstRISCV64", "Requirements/QStreamOfRISCV64",
     "Requirements/StreamRemoteFin", "Requirements/StreamReset",),
    ("Models/GSAllocRISCV64", "Models/GSPushRISCV64", "Models/HeapFreeRISCV64",
     "Models/HeapFreeX86_64", "Models/IdxDelX86_64", "Models/IdxFindRISCV64Schedule",
     "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64", "Models/QFinRISCV64",
     "Models/QStreamOfRISCV64Schedule", "Models/StreamResetRISCV64", "Models/TopicFindX86_64Contract",
     "Proofs/VarintGetX86_64", "Reference/PBVarint", "Requirements/IdxDel",
     "Requirements/KeepOutboundX86_64Entry", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal", "Requirements/QFinNotify", "Requirements/StreamQueue",),
    ("Models/CandidatesX86_64Contract", "Models/HeapFreeARM64Contract",
     "Models/HeapFreeRISCV64Contract", "Models/HeapFreeX86_64Contract",
     "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract", "Models/TopicGetScanX86_64",
     "Proofs/VarintGetX86_64Replay", "Reference/PBHead", "Requirements/IdxFindX86_64Equal",
     "Requirements/MsPutRISCV64Equal", "Requirements/OnStreamCloseARM64Equal",
     "Requirements/OnStreamCloseRISCV64Equal", "Requirements/OnStreamCloseX86_64Equal",
     "Requirements/QFin",),
    ("Models/CandidatesX86_64Trace", "Models/GSAllocARM64", "Models/GSAllocX86_64",
     "Models/GSPushARM64", "Models/GSPushX86_64", "Models/HeapAllocARM64", "Models/HeapAllocX86_64",
     "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/StreamQueueX86_64",
     "Models/StreamResetARM64", "Models/StreamResetX86_64", "Models/TopicGetScanX86_64Contract",
     "Proofs/VarintGetX86_64Terminal", "Reference/GSRpc", "Reference/PBBytes",
     "Requirements/HeapFreeX86_64Equal",),
    ("Models/GSAllocRISCV64Contract", "Models/GSPushARM64Contract", "Models/GSPushRISCV64Contract",
     "Models/GSPushX86_64Contract", "Models/GSRpcARM64", "Models/GSRpcRISCV64", "Models/GSRpcX86_64",
     "Models/PBBytesX86_64", "Models/QFinNotifyRISCV64Contract", "Models/StreamResetARM64Contract",
     "Models/StreamResetRISCV64Contract", "Models/StreamResetX86_64Contract",
     "Proofs/VarintGetX86_64Payload", "Reference/GSSendExt", "Reference/GSSendIds",
     "Reference/GSSendSub", "Requirements/GSRpc", "Requirements/HeapFreeARM64Equal",
     "Requirements/HeapFreeRISCV64Equal", "Requirements/PBBytes",),
    ("Models/GSAllocARM64Contract", "Models/GSAllocX86_64Contract", "Models/GSRpcRISCV64Contract",
     "Models/GSSendExtRISCV64", "Models/GSSendIdsARM64", "Models/GSSendIdsRISCV64",
     "Models/GSSendIdsX86_64", "Models/GSSendSubRISCV64", "Models/HeapAllocARM64Contract",
     "Models/HeapAllocX86_64Contract", "Models/IdxDelX86_64Contract", "Models/PBBytesX86_64Contract",
     "Models/QFinRISCV64Contract", "Reference/GSIDontWant", "Reference/GossipOutReady",
     "Requirements/GSAllocRISCV64Equal", "Requirements/GSPushARM64Equal",
     "Requirements/GSPushRISCV64Equal", "Requirements/GSPushX86_64Equal", "Requirements/GSSendExt",
     "Requirements/GSSendIds", "Requirements/GSSendSub", "Requirements/StreamResetRISCV64Equal",),
    ("Models/GSIDontWantARM64", "Models/GSIDontWantRISCV64", "Models/GSIDontWantX86_64",
     "Models/GSRpcARM64Contract", "Models/GSRpcX86_64Contract", "Models/GSSendExtRISCV64Contract",
     "Models/GSSendIdsRISCV64Contract", "Models/GSSendSubRISCV64Contract",
     "Models/GossipOutReadyRISCV64", "Models/IdxDelX86_64Schedule", "Requirements/GSAllocARM64Equal",
     "Requirements/GSAllocX86_64Equal", "Requirements/GSIDontWant", "Requirements/GSRpcRISCV64Equal",
     "Requirements/GossipOutReady", "Requirements/HeapAllocARM64Equal",
     "Requirements/HeapAllocX86_64Equal", "Requirements/PBBytesX86_64Equal",),
    ("Models/GSSendIdsARM64Contract", "Models/GSSendIdsX86_64Contract",
     "Models/StreamQueueX86_64Contract", "Requirements/GSRpcARM64Equal",
     "Requirements/GSRpcX86_64Equal", "Requirements/GSSendExtRISCV64Equal",
     "Requirements/GSSendIdsRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",
     "Requirements/IdxDelX86_64Equal",),
    ("Models/GSIDontWantRISCV64Contract", "Models/GSSendIdsARM64Run", "Models/GSSendIdsX86_64Run",
     "Models/GossipOutReadyRISCV64Contract", "Models/StreamQueueX86_64Schedule",),
    ("Requirements/GSIDontWantRISCV64Equal", "Requirements/GSSendIdsARM64Equal",
     "Requirements/GSSendIdsX86_64Equal", "Requirements/StreamQueueX86_64Equal",),
    ("Models/GSIDontWantARM64Segments", "Models/GSIDontWantX86_64Segments",),
    ("Models/GSIDontWantARM64Contract", "Models/GSIDontWantX86_64Contract",),
    ("Requirements/GSIDontWantARM64Equal", "Requirements/GSIDontWantX86_64Equal",),
)
SUBMISSION = (
    ("GSIDontWantARM64Steps", "GSIDontWantRISCV64Decode", "GSIDontWantWords",
     "GSIDontWantX86_64Steps",),
    ("GSIDontWantARM64Segments", "GSIDontWantRISCV64Fetch", "GSIDontWantX86_64Segments",),
    ("GSIDontWantARM64Memory", "GSIDontWantRISCV64Boundary", "GSIDontWantX86_64Memory",),
    ("GSIDontWantARM64Start", "GSIDontWantRISCV64Memory", "GSIDontWantX86_64Start",),
    ("GSIDontWantARM64Threshold", "GSIDontWantRISCV64Ops", "GSIDontWantX86_64Threshold",),
    ("GSIDontWantARM64ReadFlags", "GSIDontWantARM64ReadMember", "GSIDontWantARM64ReadPartial",
     "GSIDontWantARM64ReadSender", "GSIDontWantARM64ReadStream", "GSIDontWantARM64ReadTag",
     "GSIDontWantARM64ReadTest", "GSIDontWantRISCV64Recorded", "GSIDontWantX86_64ReadFlags",
     "GSIDontWantX86_64ReadMember", "GSIDontWantX86_64ReadPartial", "GSIDontWantX86_64ReadSender",
     "GSIDontWantX86_64ReadStream", "GSIDontWantX86_64ReadTag", "GSIDontWantX86_64ReadTest",),
    ("GSIDontWantARM64Select", "GSIDontWantRISCV64Delta", "GSIDontWantX86_64Select",),
    ("GSIDontWantARM64Return", "GSIDontWantRISCV64Frame", "GSIDontWantX86_64Return",),
    ("GSIDontWantARM64Spill", "GSIDontWantRISCV64Control", "GSIDontWantRISCV64Stack",
     "GSIDontWantX86_64Spill",),
    ("GSIDontWantARM64Reload", "GSIDontWantRISCV64Restore", "GSIDontWantRISCV64Transfer",
     "GSIDontWantX86_64Reload",),
    ("GSIDontWantARM64Launch", "GSIDontWantRISCV64Branch", "GSIDontWantX86_64Launch",),
    ("GSIDontWantARM64Loop", "GSIDontWantRISCV64Ready", "GSIDontWantX86_64Loop",),
    ("GSIDontWantARM64Equal", "GSIDontWantRISCV64Advance", "GSIDontWantRISCV64Init",
     "GSIDontWantRISCV64ReadFlags", "GSIDontWantRISCV64ReadMember", "GSIDontWantRISCV64ReadPartial",
     "GSIDontWantRISCV64ReadSender", "GSIDontWantRISCV64ReadStream", "GSIDontWantRISCV64ReadTag",
     "GSIDontWantRISCV64ReadTest", "GSIDontWantRISCV64Safety", "GSIDontWantRISCV64Spill",
     "GSIDontWantRISCV64Start", "GSIDontWantX86_64Equal",),
    ("GSIDontWantRISCV64Reload", "GSIDontWantRISCV64Select", "GSIDontWantRISCV64Send",),
    ("GSIDontWantRISCV64Loop",),
    ("GSIDontWantRISCV64Complete",),
    ("GSIDontWantRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.GSIDontWant" then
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
    if len(prior) != 8534:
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
        filename = f"GSIDontWant{isa}Equal"
        prefix = f"Libp2p.GSIDontWant.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="gs-idontwant-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
