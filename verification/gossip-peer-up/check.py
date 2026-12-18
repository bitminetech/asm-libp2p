#!/usr/bin/env python3
"""Check the GossipSub peer initialization Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/gossip-peer-up")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "2fb5d180e864dd596c9eaa513df1274bda05ed4b"
PRIOR_CANDIDATE = "ead1712e51bed8ea0594d94163bbe1d08d900217"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("AllocSlotRISCV64Decode", "AllocSlotRISCV64Interleavings", "AllocSlotReference",
     "AllocSlotX86_64Steps", "BehaviourPenaltyRISCV64Decode", "CheckAddrRISCV64Decode",
     "GSAllocARM64Steps", "GSAllocRISCV64Decode", "GSAllocReference", "GSPushFields",
     "GSPushRISCV64Decode", "GSRpcRISCV64Decode", "GSSendSubRISCV64Decode",
     "GossipOutReadyRISCV64Decode", "GsProposalARM64Steps", "GsProposalRISCV64Decode",
     "GsProposalX86_64Steps", "HeapAllocARM64Steps", "HeapAllocReference", "HeapFreeARM64Steps",
     "HeapFreeMetadata", "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique", "IdLessRISCV64Decode",
     "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxAddRISCV64Decode",
     "IdxAddRISCV64Interleavings", "IdxAddReduction", "IdxDelRISCV64Decode", "IdxFindLayout",
     "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode", "MsProtoPutRISCV64Decode",
     "MsProtoPutRISCV64Interleavings", "MsProtoPutReference", "MsProtoPutX86_64Steps",
     "MsPutRISCV64Decode", "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps",
     "MuxRstARM64Steps", "MuxRstRISCV64Decode", "MuxRstRISCV64Interleavings", "MuxRstRISCV64RAM",
     "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference",
     "OnStreamCloseX86_64Steps", "PeerConnsRISCV64Decode", "PeerEvictARM64Steps",
     "PeerEvictReference", "PeerEvictX86_64Steps", "PeerOtherX86_64Steps", "PeerReleaseReference",
     "PeerReleaseX86_64Steps", "QEventRISCV64Decode", "QEventRISCV64Interleavings",
     "QFinRISCV64Decode", "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "SeenDropTailRISCV64Decode", "ShellLayoutRISCV64Decode", "ShellLayoutReference",
     "StreamFreeARM64Timing", "StreamFreeRISCV64Decode", "StreamFreeRISCV64Timing",
     "StreamFreeReference", "StreamFreeX86_64Timing", "StreamMsOutARM64Steps",
     "StreamMsOutRISCV64Decode", "StreamMsProtoARM64Steps", "StreamMsProtoRISCV64Decode",
     "StreamNewARM64Timing", "StreamNewRISCV64Decode", "StreamNewRISCV64Timing",
     "StreamNewX86_64Timing", "StreamOpenRISCV64Decode", "StreamOpenWords", "StreamProposeARM64Steps",
     "StreamProposeRISCV64Decode", "StreamQueueARM64Steps", "StreamQueueRISCV64Decode",
     "StreamResetARM64Steps", "StreamResetRISCV64Decode", "StreamResetX86_64Steps",),
    ("AllocSlotRISCV64Fetch", "AllocSlotRISCV64Steps", "AllocSlotX86_64Locality",
     "AllocSlotX86_64Segments", "BehaviourPenaltyRISCV64Fetch", "CheckAddrRISCV64Fetch",
     "GSAllocARM64Segments", "GSAllocRISCV64Fetch", "GSAllocRISCV64Unique", "GSAllocX86_64Effects",
     "GSPushRISCV64Fetch", "GSPushRISCV64Unique", "GSRpcRISCV64Fetch", "GSSendSubRISCV64Fetch",
     "GossipOutReadyRISCV64Fetch", "GsProposalARM64Concurrency", "GsProposalARM64Serial",
     "GsProposalRISCV64Fetch", "GsProposalX86_64Concurrency", "GsProposalX86_64Serial",
     "HeapAllocARM64Segments", "HeapAllocX86_64Effects", "HeapFreeARM64Segments", "HeapFreeFields",
     "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxAddRISCV64Fetch",
     "IdxAddRISCV64Steps", "IdxDelRISCV64Fetch", "IdxDelRISCV64Unique", "IdxDelReference",
     "IdxDelX86_64Effects", "IdxFindBounds", "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps",
     "IdxFindX86_64Locality", "IdxFindX86_64Segments", "KeepOutboundRISCV64Fetch",
     "ListOutboundRISCV64Fetch", "McSentX86_64Steps", "MsProtoPutRISCV64Fetch",
     "MsProtoPutRISCV64Steps", "MsProtoPutX86_64Locality", "MsProtoPutX86_64Segments",
     "MsPutRISCV64Fetch", "MsPutRISCV64Steps", "MsPutX86_64Locality", "MsPutX86_64Segments",
     "MuxRstARM64", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps",
     "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "PeerReleaseX86_64Locality", "PeerReleaseX86_64Segments",
     "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenDropTailRISCV64Fetch",
     "SeenFindReference", "ShellLayoutARM64Steps", "ShellLayoutRISCV64Steps",
     "StreamFreeRISCV64Fetch", "StreamFreeX86_64Steps", "StreamMsOutARM64Segments",
     "StreamMsOutRISCV64Fetch", "StreamMsOutX86_64Effects", "StreamMsProtoARM64Segments",
     "StreamMsProtoRISCV64Fetch", "StreamMsProtoX86_64Effects", "StreamNewRISCV64Fetch",
     "StreamNewReference", "StreamNewX86_64Steps", "StreamOpenRISCV64Fetch",
     "StreamOpenX86_64Effects", "StreamProposeARM64Segments", "StreamProposeRISCV64Fetch",
     "StreamProposeX86_64Effects", "StreamQueueARM64Segments", "StreamQueueRISCV64Fetch",
     "StreamQueueX86_64Effects", "StreamResetARM64Segments", "StreamResetRISCV64Fetch",
     "StreamResetRISCV64Unique", "StreamResetX86_64Segments",),
    ("AllocSlotARM64Steps", "AllocSlotRISCV64RAM", "AllocSlotX86_64Memory", "AllocSlotX86_64Schedule",
     "BehaviourPenaltyRISCV64Retire", "CheckAddrRISCV64Steps", "GSAllocX86_64Part0",
     "GSAllocX86_64Part1", "GSAllocX86_64Part2", "GsProposalARM64Equal", "GsProposalRISCV64Scalar",
     "GsProposalX86_64Equal", "HeapAllocX86_64Part0", "HeapAllocX86_64Part1", "HeapAllocX86_64Part2",
     "HeapFreeWords", "HeapFreeX86_64Effect", "IdLessRISCV64Boundary", "IdxAddRISCV64RAM",
     "IdxDelBounds", "IdxDelX86_64Part0", "IdxDelX86_64Part1", "IdxDelX86_64Part2",
     "IdxFindARM64Steps", "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop",
     "IdxFindX86_64Schedule", "ListOutboundRISCV64Steps", "MsProtoPutARM64Steps",
     "MsProtoPutRISCV64RAM", "MsProtoPutX86_64Loop", "MsProtoPutX86_64Schedule", "MsPutARM64Steps",
     "MsPutRISCV64RAM", "MsPutX86_64Loop", "MsPutX86_64Schedule", "MuxRstRISCV64Boundary",
     "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM",
     "OnStreamCloseX86_64Ready", "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps",
     "PeerReleaseX86_64Loop", "PeerReleaseX86_64Schedule", "QEventRISCV64Boundary",
     "QEventRISCV64Steps", "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps",
     "StreamFreeX86_64Segments", "StreamMsOutRISCV64Unique", "StreamMsOutX86_64Steps",
     "StreamMsProtoRISCV64Unique", "StreamMsProtoX86_64Steps", "StreamNewWrites",
     "StreamNewX86_64Segments", "StreamOpenX86_64Step0", "StreamOpenX86_64Step112",
     "StreamOpenX86_64Step16", "StreamOpenX86_64Step32", "StreamOpenX86_64Step48",
     "StreamOpenX86_64Step64", "StreamOpenX86_64Step80", "StreamOpenX86_64Step96",
     "StreamProposeRISCV64Unique", "StreamProposeX86_64Steps", "StreamQueueRISCV64Unique",
     "StreamQueueX86_64Steps",),
    ("AllocSlotARM64Frame", "AllocSlotARM64Schedule", "AllocSlotRISCV64Boundary",
     "AllocSlotX86_64Clear", "GSAllocRISCV64Boundary", "GSAllocWords", "GSAllocX86_64Steps",
     "GSPushRISCV64Boundary", "GSRpcRISCV64Boundary", "GSSendSubRISCV64Boundary",
     "GossipOutReadyRISCV64Boundary", "GsProposalRISCV64RAM", "HeapAllocWords",
     "HeapAllocX86_64Steps", "HeapFreeRISCV64Boundary", "HeapFreeX86_64Steps0",
     "HeapFreeX86_64Steps1", "HeapFreeX86_64Steps2", "IdLessRISCV64Support", "IdxAddRISCV64Boundary",
     "IdxDelARM64Length", "IdxDelARM64Steps", "IdxDelRISCV64Boundary", "IdxDelRISCV64Length",
     "IdxDelX86_64Length", "IdxDelX86_64Steps", "IdxFindARM64Frame", "IdxFindARM64Schedule",
     "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "MsProtoPutARM64Frame",
     "MsProtoPutARM64Schedule", "MsProtoPutRISCV64Boundary", "MsProtoPutX86_64Call",
     "MsPutARM64Frame", "MsPutARM64Schedule", "MsPutRISCV64Boundary", "MsPutX86_64Call",
     "MuxRstRISCV64Support", "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary",
     "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule", "PeerReleaseX86_64Call",
     "QEventRISCV64Support", "QFinRISCV64Boundary", "QStreamOfRISCV64Support",
     "SeenDropTailReference", "SeenFindTransport", "StreamFreeARM64Steps",
     "StreamFreeRISCV64Boundary", "StreamMsOutX86_64Segments", "StreamMsProtoX86_64Segments",
     "StreamNewARM64Steps", "StreamNewRISCV64Boundary", "StreamOpenARM64Steps",
     "StreamOpenRISCV64Boundary", "StreamOpenReadSlot", "StreamOpenX86_64Steps",
     "StreamProposeX86_64Segments", "StreamQueueX86_64Segments", "StreamResetFields",
     "StreamResetRISCV64Boundary",),
    ("AllocSlotARM64Memory", "AllocSlotRISCV64Locality", "AllocSlotX86_64Visit", "GSAllocRISCV64Safe",
     "GSAllocX86_64Segments", "GSRpcWords", "GsProposalRISCV64Locality", "HeapAllocX86_64Segments",
     "HeapFreeX86_64Steps", "IdxAddRISCV64Locality", "IdxDelARM64Segments", "IdxDelX86_64Segments",
     "IdxFindARM64Loop", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse",
     "KeepOutboundRISCV64Boundary", "MsProtoPutARM64Loop", "MsProtoPutRISCV64Locality",
     "MsProtoPutX86_64Equal", "MsPutARM64Loop", "MsPutRISCV64Locality", "MsPutX86_64Equal",
     "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop",
     "PeerReleaseX86_64Equal", "SeenDropTailRISCV64Boundary", "SeenDropTailTransport",
     "StreamFreeARM64Segments", "StreamMsOutRISCV64Boundary", "StreamMsProtoRISCV64Boundary",
     "StreamNewARM64Segments", "StreamOpenARM64Segments", "StreamOpenX86_64Segments",
     "StreamProposeRISCV64Boundary", "StreamQueueRISCV64Boundary", "StreamQueueReference",
     "StreamResetView",),
    ("AllocSlotARM64Clear", "AllocSlotRISCV64Path", "AllocSlotX86_64Loop", "GSRpcEdits",
     "GSRpcLimits", "GsProposalRISCV64Memory", "HeapFreeX86_64Segments", "IdxAddRISCV64Path",
     "IdxFindARM64Bytes", "IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar",
     "MsProtoPutARM64Call", "MsProtoPutRISCV64Path", "MsPutARM64Call", "MsPutRISCV64Path",
     "OnStreamCloseRISCV64Path", "PeerEvictX86_64Unique", "PeerReleaseARM64Call",
     "StreamMsOutReference", "StreamMsProtoReference", "StreamQueueInputs", "StreamResetTrailer",),
    ("AllocSlotARM64Visit", "AllocSlotRISCV64Observations", "AllocSlotRISCV64Scalar",
     "AllocSlotX86_64Call", "GSSendExtWords", "GSSendSubWords", "GsProposalRISCV64Path",
     "IdxAddRISCV64Scalar", "IdxFindARM64Traverse", "IdxFindRISCV64Observations",
     "IdxFindRISCV64Scalar", "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsProtoPutARM64Equal",
     "MsProtoPutRISCV64Observations", "MsProtoPutRISCV64Scalar", "MsPutARM64Equal",
     "MsPutRISCV64Observations", "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations",
     "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal", "StreamMsOutCodec", "StreamMsProtoCodec",
     "StreamProposeReference",),
    ("AllocSlotARM64Loop", "AllocSlotRISCV64Ops", "AllocSlotX86_64Equal", "GSSendSubSpan",
     "GossipOutReadyReference", "GsProposalRISCV64Steps", "IdxFindARM64Call", "IdxFindRISCV64Ops",
     "KeepOutboundRISCV64Access", "MsProtoPutRISCV64Branches", "MsProtoPutRISCV64Ops",
     "MsPutRISCV64Branches", "MsPutRISCV64Ops", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory",
     "PeerEvictX86_64Memory",),
    ("AllocSlotARM64Call", "AllocSlotRISCV64Store", "GSAllocARM64Memory", "GSAllocRISCV64Memory",
     "GSPushRISCV64Memory", "GSRpcRISCV64Memory", "GSSendSubRISCV64Memory",
     "GossipOutReadyRISCV64Memory", "GsProposalRISCV64Schedule", "HeapAllocARM64Memory",
     "HeapFreeARM64Memory", "HeapFreeRISCV64Memory", "IdxDelARM64Memory", "IdxDelRISCV64Memory",
     "IdxDelX86_64Memory", "IdxFindARM64Equal", "KeepOutboundRISCV64Memory", "MsProtoPutRISCV64Store",
     "MsPutRISCV64Store", "OnStreamCloseRISCV64Return", "PeerEvictARM64Setup", "PeerEvictX86_64Setup",
     "QFinRISCV64Ops", "SeenDropTailRISCV64Memory", "StreamFreeRISCV64Memory",
     "StreamMsOutRISCV64Memory", "StreamMsProtoRISCV64Memory", "StreamNewRISCV64Memory",
     "StreamOpenRISCV64Memory", "StreamProposeRISCV64Memory", "StreamQueueRISCV64Memory",
     "StreamResetRISCV64Memory",),
    ("AllocSlotARM64Equal", "AllocSlotRISCV64Return", "GSAllocARM64Back", "GSAllocARM64Safe",
     "GSAllocRISCV64Ops", "GSAllocX86_64Memory", "GSPushRISCV64Ops", "GSRpcRISCV64Ops",
     "GSSendSubRISCV64Ops", "GossipOutReadyRISCV64Ops", "GsProposalRISCV64Equal",
     "HeapAllocARM64Back", "HeapAllocARM64Safe", "HeapAllocX86_64Memory", "HeapFreeARM64ABI",
     "HeapFreeARM64Entry", "HeapFreeARM64Flags", "HeapFreeARM64Probe", "HeapFreeARM64Top",
     "HeapFreeRISCV64Ops", "HeapFreeX86_64Memory", "IdxDelARM64Frame", "IdxDelRISCV64Ops",
     "IdxDelX86_64Frame", "KeepOutboundRISCV64BranchOps", "MsProtoPutRISCV64Return",
     "MsPutRISCV64Return", "OnStreamCloseRISCV64Ops", "PeerEvictARM64Unique", "PeerEvictARM64Visit",
     "PeerEvictX86_64Visit", "SeenDropTailRISCV64Ops", "StreamFreeRISCV64Ops",
     "StreamMsOutRISCV64Ops", "StreamMsProtoRISCV64Ops", "StreamNewRISCV64Ops",
     "StreamOpenRISCV64Ops", "StreamProposeRISCV64Ops", "StreamQueueRISCV64Ops",
     "StreamResetRISCV64Ops",),
    ("AllocSlotRISCV64Clear", "GSAllocARM64Advance", "GSAllocARM64Exhausted", "GSAllocARM64Finish",
     "GSAllocARM64Grow", "GSAllocARM64Init", "GSAllocARM64Ready", "GSAllocARM64Split",
     "GSAllocARM64Start", "GSAllocARM64Take", "GSAllocARM64TakeNext", "GSAllocARM64Toolarge",
     "GSAllocRISCV64Recorded", "GSAllocX86_64Back", "GSAllocX86_64Safe", "GSPushRISCV64Recorded",
     "GSRpcRISCV64Recorded", "GSSendSubRISCV64Recorded", "GossipOutReadyRISCV64Recorded",
     "HeapAllocARM64Advance", "HeapAllocARM64Exhausted", "HeapAllocARM64Finish", "HeapAllocARM64Grow",
     "HeapAllocARM64Ready", "HeapAllocARM64Split", "HeapAllocARM64Start", "HeapAllocARM64Take",
     "HeapAllocARM64TakeNext", "HeapAllocARM64Toolarge", "HeapAllocX86_64Back", "HeapAllocX86_64Safe",
     "HeapFreeARM64Detach00", "HeapFreeARM64Detach01", "HeapFreeARM64Detach10",
     "HeapFreeARM64Detach11", "HeapFreeARM64Insert0", "HeapFreeARM64Insert1", "HeapFreeARM64Setup",
     "HeapFreeRISCV64Recorded", "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1",
     "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1", "HeapFreeX86_64Leave", "HeapFreeX86_64Parts",
     "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1", "HeapFreeX86_64Setup", "HeapFreeX86_64Top0",
     "HeapFreeX86_64Top1", "IdxDelARM64Init", "IdxDelARM64Rounds", "IdxDelRISCV64Recorded",
     "IdxDelX86_64Init", "IdxDelX86_64Rounds", "MsProtoPutRISCV64Loop", "MsPutRISCV64Loop",
     "PeerEvictARM64Dispatch", "PeerEvictX86_64Dispatch", "SeenDropTailRISCV64Recorded",
     "StreamFreeRISCV64Recorded", "StreamMsOutRISCV64Recorded", "StreamMsProtoRISCV64Recorded",
     "StreamNewRISCV64Recorded", "StreamOpenRISCV64Recorded", "StreamProposeRISCV64Recorded",
     "StreamQueueRISCV64Recorded", "StreamResetRISCV64Recorded",),
    ("AllocSlotRISCV64Found", "GSAllocARM64Equal", "GSAllocRISCV64Branch", "GSAllocX86_64Advance",
     "GSAllocX86_64Exhausted", "GSAllocX86_64Finish", "GSAllocX86_64Grow", "GSAllocX86_64Init",
     "GSAllocX86_64Ready", "GSAllocX86_64Split", "GSAllocX86_64Start", "GSAllocX86_64Take",
     "GSAllocX86_64TakeNext", "GSAllocX86_64Toolarge", "HeapAllocARM64Equal",
     "HeapAllocX86_64Advance", "HeapAllocX86_64Exhausted", "HeapAllocX86_64Finish",
     "HeapAllocX86_64Grow", "HeapAllocX86_64Ready", "HeapAllocX86_64Split", "HeapAllocX86_64Start",
     "HeapAllocX86_64Take", "HeapAllocX86_64TakeNext", "HeapAllocX86_64Toolarge", "HeapFreeARM64Walk",
     "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar", "HeapFreeX86_64Detach00",
     "HeapFreeX86_64Detach01", "HeapFreeX86_64Detach10", "HeapFreeX86_64Detach11",
     "HeapFreeX86_64Promote", "IdxDelARM64Bytes", "IdxDelRISCV64Branch", "IdxDelX86_64Bytes",
     "MsProtoPutRISCV64Setup", "MsPutRISCV64Setup", "PeerEvictARM64Call", "PeerEvictX86_64Nested",
     "SeenDropTailRISCV64Branch", "StreamFreeRISCV64Delta", "StreamNewRISCV64Delta",
     "StreamOpenRISCV64Delta", "StreamQueueRISCV64Branch", "StreamResetRISCV64Branch",),
    ("AllocSlotRISCV64Loop", "GSAllocX86_64Equal", "HeapAllocX86_64Equal", "HeapFreeARM64Equal",
     "HeapFreeRISCV64Loop", "HeapFreeX86_64Walk", "IdxDelARM64Hash", "IdxDelRISCV64Loads",
     "IdxDelX86_64Hash", "MsProtoPutRISCV64Call", "MsPutRISCV64Call", "PeerEvictARM64Finish",
     "PeerEvictX86_64Call", "StreamQueueRISCV64Control",),
    ("AllocSlotRISCV64Call", "HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1",
     "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00",
     "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11",
     "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0",
     "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0",
     "HeapFreeRISCV64Top1", "HeapFreeX86_64Equal", "IdxDelARM64Start", "IdxDelRISCV64Intact",
     "IdxDelX86_64Start", "MsProtoPutRISCV64Equal", "MsPutRISCV64Equal", "PeerEvictARM64Safety",
     "PeerEvictX86_64Finish", "StreamResetARM64Memory",),
    ("AllocSlotRISCV64Equal", "GSAllocRISCV64Ready", "HeapFreeRISCV64Walk", "IdxDelARM64Probe",
     "IdxDelRISCV64Control", "IdxDelX86_64Probe", "PeerEvictARM64Equal", "PeerEvictX86_64Safety",
     "StreamResetARM64Setup", "StreamResetX86_64Memory",),
    ("GSAllocRISCV64Control", "HeapFreeRISCV64Finish", "IdxDelARM64Occupied", "IdxDelRISCV64Frame",
     "IdxDelX86_64Occupied", "PeerEvictX86_64Equal", "StreamNewARM64Memory", "StreamResetARM64Call",
     "StreamResetX86_64Setup",),
    ("GSAllocRISCV64Frame", "HeapFreeRISCV64Safety", "IdxDelARM64Finish", "IdxDelRISCV64Bytes",
     "IdxDelRISCV64Init", "IdxDelRISCV64Start", "IdxDelX86_64Finish", "IdxDelX86_64Jumps",
     "StreamNewARM64Reads", "StreamNewARM64Return", "StreamResetARM64Restore",
     "StreamResetX86_64Call",),
    ("GSAllocRISCV64Advance", "GSAllocRISCV64Exhausted", "GSAllocRISCV64Finish", "GSAllocRISCV64Grow",
     "GSAllocRISCV64Init", "GSAllocRISCV64Large", "GSAllocRISCV64Select", "GSAllocRISCV64Split",
     "GSAllocRISCV64Start", "GSAllocRISCV64Take", "GSAllocRISCV64TakeNext", "HeapFreeRISCV64Equal",
     "IdxDelARM64Advance", "IdxDelRISCV64Rounds", "IdxDelX86_64Advance", "StreamNewARM64Start",
     "StreamResetARM64Equal", "StreamResetX86_64Resume",),
    ("GSAllocRISCV64Equal", "GSPushRISCV64Frame", "IdxDelARM64Move", "IdxDelRISCV64Hash",
     "IdxDelX86_64Move", "StreamFreeARM64Memory", "StreamNewARM64Select", "StreamResetRISCV64Frame",
     "StreamResetX86_64Restore",),
    ("GSPushRISCV64Finish", "GSPushRISCV64Transfer", "GSRpcRISCV64Frame", "GSRpcRISCV64Unique",
     "IdxDelARM64Sides", "IdxDelRISCV64Probe", "IdxDelX86_64Sides", "StreamFreeARM64Return",
     "StreamFreeARM64Start", "StreamNewARM64Owner", "StreamNewARM64Ready", "StreamResetRISCV64Setup",
     "StreamResetX86_64Equal",),
    ("GSPushRISCV64Nested", "GSRpcRISCV64Control", "GSRpcRISCV64Delta", "GSRpcRISCV64Transfer",
     "IdxDelARM64Choose", "IdxDelRISCV64Advance", "IdxDelRISCV64Move", "IdxDelRISCV64Occupied",
     "IdxDelX86_64Choose", "StreamFreeARM64Calls", "StreamNewARM64OwnerIndex",
     "StreamResetRISCV64Transfer",),
    ("GSPushRISCV64Control", "GSRpcRISCV64Byte", "GSRpcRISCV64Spills", "IdxDelARM64Traverse",
     "IdxDelRISCV64Sides", "IdxDelX86_64Traverse", "StreamFreeARM64Work",
     "StreamNewARM64OwnerProduct", "StreamResetRISCV64Test",),
    ("GSPushRISCV64Read", "GSRpcRISCV64Nested", "GSRpcRISCV64Read", "GSRpcRISCV64Shifts",
     "IdxDelARM64Verify", "IdxDelRISCV64Choose", "IdxDelX86_64Verify", "StreamFreeARM64Nested",
     "StreamNewARM64Populate", "StreamResetRISCV64Enter", "StreamResetRISCV64Finish",),
    ("GSPushRISCV64Tag", "GSRpcRISCV64Held", "IdxDelARM64Equal", "IdxDelRISCV64Traverse",
     "IdxDelX86_64Equal", "StreamFreeARM64Record", "StreamNewARM64Index", "StreamResetRISCV64Nested",
     "StreamResetRISCV64Trailer",),
    ("GSPushRISCV64Peer", "GSRpcRISCV64Check", "GSRpcRISCV64Finish", "GSRpcRISCV64Inner",
     "GSRpcRISCV64Key", "GSRpcRISCV64Lengths", "GSRpcRISCV64Outer", "GSRpcRISCV64Reserve",
     "GSRpcRISCV64Start", "IdxDelRISCV64Verify", "StreamFreeARM64Gossip", "StreamFreeARM64Next",
     "StreamFreeARM64Owner", "StreamFreeARM64Restore", "StreamNewARM64Connect",
     "StreamQueueARM64Memory", "StreamQueueX86_64Memory", "StreamResetRISCV64Call",
     "StreamResetRISCV64Exit",),
    ("GSPushRISCV64Size", "GSRpcRISCV64Before", "GSRpcRISCV64Emit", "IdxDelRISCV64Footprint",
     "IdxDelRISCV64Safe", "StreamFreeARM64Complete", "StreamFreeX86_64Memory",
     "StreamMsOutARM64Buffer", "StreamMsOutX86_64Buffer", "StreamMsProtoARM64Buffer",
     "StreamMsProtoX86_64Buffer", "StreamNewARM64Back", "StreamQueueARM64Start",
     "StreamQueueX86_64Start", "StreamResetRISCV64Equal",),
    ("GSPushRISCV64Gates", "GSRpcRISCV64Phase", "IdxDelRISCV64Equal", "StreamFreeARM64Bound",
     "StreamFreeRISCV64Frame", "StreamFreeX86_64Start", "StreamNewARM64Verify",
     "StreamNewRISCV64Frame", "StreamOpenRISCV64Frame", "StreamQueueARM64Alloc",
     "StreamQueueX86_64Alloc",),
    ("GSPushRISCV64Chunk", "GSPushRISCV64Release", "GSRpcRISCV64Safety", "SeenDropTailRISCV64Start",
     "StreamFreeARM64Equal", "StreamFreeRISCV64Control", "StreamFreeRISCV64Stack",
     "StreamFreeX86_64Calls", "StreamFreeX86_64Return", "StreamNewARM64Bound",
     "StreamNewRISCV64Control", "StreamNewRISCV64Stack", "StreamOpenRISCV64Control",
     "StreamOpenRISCV64Stack", "StreamQueueARM64Saved", "StreamQueueX86_64Saved",),
    ("GSPushRISCV64Attach", "GSRpcRISCV64Equal", "SeenDropTailRISCV64Enter",
     "StreamFreeRISCV64Transfer", "StreamFreeX86_64Work", "StreamNewARM64Equal",
     "StreamNewRISCV64Prefix", "StreamNewRISCV64Restore", "StreamNewRISCV64Transfer",
     "StreamOpenRISCV64Transfer", "StreamQueueARM64Check", "StreamQueueX86_64Check",),
    ("GSPushRISCV64Call", "StreamFreeRISCV64Start", "StreamFreeX86_64Nested",
     "StreamNewRISCV64Branch", "StreamQueueARM64Prepare", "StreamQueueRISCV64Frame",
     "StreamQueueX86_64Prepare",),
    ("GSPushRISCV64Safety", "StreamFreeRISCV64Calls", "StreamFreeX86_64Record",
     "StreamNewRISCV64Start", "StreamQueueARM64Commit", "StreamQueueRISCV64Calls",
     "StreamQueueX86_64Commit",),
    ("GSPushRISCV64Equal", "StreamFreeX86_64Gossip", "StreamFreeX86_64Next", "StreamFreeX86_64Owner",
     "StreamFreeX86_64Restore", "StreamNewRISCV64Changes", "StreamQueueARM64Copy",
     "StreamQueueRISCV64Entry", "StreamQueueRISCV64Start", "StreamQueueX86_64Copy",),
    ("GSSendSubRISCV64Frame", "GSSendSubRISCV64Unique", "StreamFreeX86_64Complete",
     "StreamNewRISCV64Lookup", "StreamQueueARM64Loop", "StreamQueueRISCV64Alloc",
     "StreamQueueX86_64Loop",),
    ("GSSendSubRISCV64Control", "GSSendSubRISCV64Delta", "StreamFreeX86_64Bound",
     "StreamNewRISCV64Test", "StreamQueueARM64Success", "StreamQueueRISCV64After",
     "StreamQueueX86_64Success",),
    ("GSSendSubRISCV64Byte", "GSSendSubRISCV64Spills", "GSSendSubRISCV64Transfer",
     "GossipOutReadyRISCV64Delta", "StreamFreeX86_64Equal", "StreamNewRISCV64Ready",
     "StreamQueueARM64Finish", "StreamQueueRISCV64Stack", "StreamQueueX86_64Finish",),
    ("GSSendSubRISCV64Nested", "GSSendSubRISCV64Shifts", "StreamNewRISCV64Owner",
     "StreamQueueARM64Equal", "StreamQueueRISCV64Byte", "StreamQueueRISCV64Check",
     "StreamQueueX86_64Equal",),
    ("GSSendSubRISCV64Congruence", "StreamMsOutARM64Memory", "StreamMsOutX86_64Memory",
     "StreamMsProtoARM64Memory", "StreamMsProtoX86_64Memory", "StreamNewRISCV64Connect",
     "StreamNewRISCV64Index", "StreamNewRISCV64Populate", "StreamNewX86_64Memory",
     "StreamQueueRISCV64Inspect",),
    ("GSSendSubRISCV64Held", "StreamMsOutARM64Start", "StreamMsOutX86_64Start",
     "StreamMsProtoARM64Start", "StreamMsProtoX86_64Start", "StreamNewRISCV64Back",
     "StreamNewX86_64Frame", "StreamQueueRISCV64Attach",),
    ("GSSendSubRISCV64ByteRead", "GSSendSubRISCV64Finish", "GSSendSubRISCV64Inner",
     "GSSendSubRISCV64Outer", "GSSendSubRISCV64Resume", "GSSendSubRISCV64Start",
     "StreamMsOutARM64Encoded", "StreamMsOutX86_64Encoded", "StreamMsProtoARM64Encoded",
     "StreamMsProtoX86_64Encoded", "StreamNewRISCV64Finish", "StreamNewX86_64Reads",
     "StreamQueueRISCV64Commit",),
    ("GSSendSubRISCV64Check", "GSSendSubRISCV64Emit", "GSSendSubRISCV64Lengths",
     "StreamMsOutARM64Packed", "StreamMsOutX86_64Packed", "StreamMsProtoARM64Packed",
     "StreamMsProtoX86_64Packed", "StreamNewRISCV64Conclude", "StreamNewX86_64Start",
     "StreamQueueRISCV64Copy",),
    ("GSSendSubRISCV64Before", "GSSendSubRISCV64Fill", "GSSendSubRISCV64Read",
     "StreamMsOutARM64Encoder", "StreamMsOutX86_64Encoder", "StreamMsProtoARM64Encoder",
     "StreamMsProtoX86_64Encoder", "StreamNewRISCV64Bound", "StreamNewX86_64Return",
     "StreamNewX86_64Select", "StreamQueueRISCV64Loop",),
    ("GSSendSubRISCV64Bound", "GSSendSubRISCV64Write", "StreamMsOutARM64Middle",
     "StreamMsOutX86_64Middle", "StreamMsProtoARM64Middle", "StreamMsProtoX86_64Middle",
     "StreamNewRISCV64Equal", "StreamNewX86_64Owner", "StreamNewX86_64Ready",
     "StreamQueueRISCV64Success",),
    ("GSSendSubRISCV64Copy", "GSSendSubRISCV64Safety", "StreamMsOutARM64Queue",
     "StreamMsOutX86_64Queue", "StreamMsProtoARM64Queue", "StreamMsProtoX86_64Queue",
     "StreamNewX86_64Populate", "StreamQueueRISCV64Finish",),
    ("GSSendSubRISCV64CopyRun", "StreamMsOutARM64Finish", "StreamMsOutX86_64Finish",
     "StreamMsProtoARM64Finish", "StreamMsProtoX86_64Finish", "StreamNewX86_64Index",
     "StreamQueueRISCV64Equal",),
    ("GSSendSubRISCV64Options", "StreamMsOutARM64Equal", "StreamMsOutRISCV64Frame",
     "StreamMsOutX86_64Equal", "StreamMsProtoARM64Equal", "StreamMsProtoRISCV64Frame",
     "StreamMsProtoX86_64Equal", "StreamNewX86_64Connect",),
    ("GSSendSubRISCV64Queue", "StreamMsOutRISCV64Calls", "StreamMsProtoRISCV64Calls",
     "StreamNewX86_64Back", "StreamProposeARM64Memory", "StreamProposeX86_64Memory",),
    ("GSSendSubRISCV64Send", "StreamMsOutRISCV64Buffer", "StreamMsProtoRISCV64Buffer",
     "StreamNewX86_64Verify", "StreamProposeARM64Start", "StreamProposeX86_64Start",),
    ("GSSendSubRISCV64Body", "StreamMsOutRISCV64Stack", "StreamMsProtoRISCV64Stack",
     "StreamNewX86_64Bound", "StreamProposeARM64App", "StreamProposeARM64Select",
     "StreamProposeX86_64App", "StreamProposeX86_64Select",),
    ("GSSendSubRISCV64Equal", "StreamMsOutRISCV64Queue", "StreamMsOutRISCV64Start",
     "StreamMsProtoRISCV64Queue", "StreamMsProtoRISCV64Start", "StreamNewX86_64Equal",
     "StreamProposeARM64Encoder", "StreamProposeX86_64Encoder",),
    ("GossipOutReadyRISCV64Frame", "StreamMsOutRISCV64Encoder", "StreamMsProtoRISCV64Encoder",
     "StreamProposeARM64Middle", "StreamProposeX86_64Middle",),
    ("GossipOutReadyRISCV64Control", "GossipOutReadyRISCV64Saved", "StreamMsOutRISCV64Middle",
     "StreamMsProtoRISCV64Middle", "StreamProposeARM64Queue", "StreamProposeX86_64Queue",),
    ("GossipOutReadyRISCV64Transfer", "StreamMsOutRISCV64Finish", "StreamMsProtoRISCV64Finish",
     "StreamProposeARM64Finish", "StreamProposeX86_64Finish",),
    ("GossipOutReadyRISCV64Flags", "StreamMsOutRISCV64Equal", "StreamMsProtoRISCV64Equal",
     "StreamProposeARM64Equal", "StreamProposeX86_64Equal",),
    ("StreamFreeRISCV64Branch", "StreamOpenARM64Calls", "StreamOpenRISCV64Branch",
     "StreamOpenX86_64Calls", "StreamProposeRISCV64Frame",),
    ("StreamFreeRISCV64Gossip", "StreamFreeRISCV64Next", "StreamFreeRISCV64Owner",
     "StreamFreeRISCV64Retire", "StreamFreeRISCV64Return", "StreamOpenARM64Bound",
     "StreamOpenARM64Memory", "StreamOpenARM64Stable", "StreamOpenRISCV64Literal",
     "StreamOpenX86_64Bound", "StreamOpenX86_64Memory", "StreamProposeRISCV64Calls",),
    ("StreamFreeRISCV64Complete", "StreamOpenARM64Ranges", "StreamOpenARM64Trace",
     "StreamOpenX86_64Ranges", "StreamOpenX86_64Trace", "StreamProposeRISCV64Control",),
    ("StreamFreeRISCV64Bound", "StreamOpenARM64Finish", "StreamOpenARM64PathAllocate",
     "StreamOpenARM64PathBump", "StreamOpenARM64PathCheckHeader", "StreamOpenARM64PathCheckProposal",
     "StreamOpenARM64PathCleanup", "StreamOpenARM64PathClear", "StreamOpenARM64PathConfigure",
     "StreamOpenARM64PathFields", "StreamOpenARM64PathInspect", "StreamOpenARM64PathLinks",
     "StreamOpenARM64PathMux", "StreamOpenARM64PathPropose", "StreamOpenARM64PathRetire",
     "StreamOpenARM64PathReturned", "StreamOpenARM64PathSend", "StreamOpenARM64PathSuccess",
     "StreamOpenARM64PathSuccessor", "StreamOpenARM64PathUnused", "StreamOpenARM64PathYamux",
     "StreamOpenARM64Resume", "StreamOpenARM64Start", "StreamOpenX86_64Finish",
     "StreamOpenX86_64PathAllocate", "StreamOpenX86_64PathBump", "StreamOpenX86_64PathCheckHeader",
     "StreamOpenX86_64PathCheckProposal", "StreamOpenX86_64PathCleanup", "StreamOpenX86_64PathClear",
     "StreamOpenX86_64PathConfigure", "StreamOpenX86_64PathFields", "StreamOpenX86_64PathInspect",
     "StreamOpenX86_64PathLinks", "StreamOpenX86_64PathMux", "StreamOpenX86_64PathPropose",
     "StreamOpenX86_64PathRetire", "StreamOpenX86_64PathReturned", "StreamOpenX86_64PathSend",
     "StreamOpenX86_64PathSuccess", "StreamOpenX86_64PathSuccessor", "StreamOpenX86_64PathUnused",
     "StreamOpenX86_64PathYamux", "StreamOpenX86_64Resume", "StreamOpenX86_64Start",
     "StreamProposeRISCV64Start",),
    ("StreamFreeRISCV64Equal", "StreamOpenARM64Reserve", "StreamOpenX86_64Reserve",
     "StreamProposeRISCV64App", "StreamProposeRISCV64Select",),
    ("StreamOpenARM64Exit", "StreamOpenARM64Pack", "StreamOpenX86_64Exit", "StreamOpenX86_64Pack",
     "StreamProposeRISCV64Child", "StreamProposeRISCV64Encoder",),
    ("StreamOpenARM64Dispose", "StreamOpenX86_64Dispose", "StreamProposeRISCV64Middle",),
    ("StreamOpenARM64Greet", "StreamOpenX86_64Greet", "StreamProposeRISCV64Queue",),
    ("StreamOpenARM64Equal", "StreamOpenX86_64Equal", "StreamProposeRISCV64Finish",),
    ("StreamProposeRISCV64Equal",),
    ("StreamOpenRISCV64Calls",),
    ("StreamOpenRISCV64Bound",),
    ("StreamOpenRISCV64Child",),
    ("StreamOpenRISCV64ReturnCalls",),
    ("StreamOpenRISCV64Ranges",),
    ("StreamOpenRISCV64Finish", "StreamOpenRISCV64Initial", "StreamOpenRISCV64Pack",
     "StreamOpenRISCV64PathBump", "StreamOpenRISCV64PathCheckHeader",
     "StreamOpenRISCV64PathCheckProposal", "StreamOpenRISCV64PathClear",
     "StreamOpenRISCV64PathConfigure", "StreamOpenRISCV64PathInspect", "StreamOpenRISCV64PathPropose",
     "StreamOpenRISCV64PathReturned", "StreamOpenRISCV64PathSuccess", "StreamOpenRISCV64PathUnused",
     "StreamOpenRISCV64PathYamux",),
    ("StreamOpenRISCV64PathAllocate", "StreamOpenRISCV64PathCleanup", "StreamOpenRISCV64PathFields",
     "StreamOpenRISCV64PathLinks", "StreamOpenRISCV64PathMux", "StreamOpenRISCV64PathRetire",
     "StreamOpenRISCV64PathSave", "StreamOpenRISCV64PathSend", "StreamOpenRISCV64PathSuccessor",),
    ("StreamOpenRISCV64Reserve",),
    ("StreamOpenRISCV64Exit",),
    ("StreamOpenRISCV64Dispose",),
    ("StreamOpenRISCV64Greet",),
    ("StreamOpenRISCV64Verify",),
    ("StreamOpenRISCV64Safety",),
    ("StreamOpenRISCV64Equal",),
)
EXPECTED = (
    ("Models/AllocSlotRISCV64", "Models/CheckAddrRISCV64", "Models/CopyRISCV64",
     "Models/DwRingRISCV64", "Models/HandleX86_64", "Models/IdxAddRISCV64", "Models/IdxFindRISCV64",
     "Models/MplexHeaderX86_64", "Models/MsProtoPutRISCV64", "Models/MsPutRISCV64",
     "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64",
     "Models/PeerReleaseRISCV64", "Models/QStreamOfRISCV64", "Models/RISCV64FFlags",
     "Models/ShellSizeRISCV64Call", "Models/StreamIndexRISCV64", "Models/TopicTidyRISCV64",
     "Models/VarintPutARM64", "Proofs/ShellSizeRISCV64Scalar", "Reference/AllocSlot",
     "Reference/AppStream", "Reference/CheckAddr", "Reference/ConnLive", "Reference/Copy",
     "Reference/DwRing", "Reference/GsProposal", "Reference/GsReady", "Reference/Hash",
     "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd", "Reference/KeepOutbound",
     "Reference/McArgs", "Reference/McSent", "Reference/MplexHeader", "Reference/MsProtoPut",
     "Reference/MsPut", "Reference/MuxRst", "Reference/PBSize", "Reference/PeerOther",
     "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellEvent",
     "Reference/ShellLayout", "Reference/StreamIndex", "Reference/TopicTidy", "Reference/Zero",),
    ("Models/AllocSlotARM64", "Models/AllocSlotRISCV64Contract", "Models/AllocSlotX86_64",
     "Models/BehaviourPenaltyRISCV64", "Models/ConnLiveX86_64", "Models/Copy", "Models/DwRingARM64",
     "Models/DwRingX86_64", "Models/GsProposalARM64", "Models/GsProposalX86_64", "Models/IdxAddARM64",
     "Models/McSentX86_64", "Models/MplexHeaderARM64", "Models/MsProtoPutARM64",
     "Models/MsProtoPutX86_64", "Models/MsPutARM64", "Models/MsPutX86_64", "Models/MuxRstARM64",
     "Models/MuxRstRISCV64RAM", "Models/PeerOtherX86_64", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/StreamIndexARM64", "Models/StreamIndexX86_64", "Models/Zero",
     "Models/ZeroRISCV64", "Proofs/CopyRISCV64Decode", "Proofs/DwRingRISCV64Decode",
     "Proofs/HandleX86_64Steps", "Proofs/MplexHeader", "Proofs/ShellSizeRISCV64Boundary",
     "Proofs/StreamIndexRISCV64Decode", "Proofs/StreamIndexReference",
     "Proofs/TopicTidyRISCV64Decode", "Reference/GSAlloc", "Reference/GSPush", "Reference/HeapAlloc",
     "Reference/IdxFind", "Reference/OnStreamClose", "Reference/PeerEvict", "Reference/QStreamOf",
     "Reference/SeenTail", "Reference/StreamNew", "Reference/StreamRemoteFin",
     "Reference/StreamReset", "Reference/TopicFind", "Requirements/DwRingRISCV64",
     "Requirements/HeapFree", "Requirements/IdLessRISCV64", "Requirements/StreamIndexRISCV64",),
    ("Models/AllocSlotARM64Contract", "Models/AllocSlotRISCV64Schedule",
     "Models/AllocSlotX86_64Contract", "Models/CopyARM64", "Models/CopyRISCV64Contract",
     "Models/CopyX86_64", "Models/DwRingRISCV64Schedule", "Models/GsProposalRISCV64",
     "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract",
     "Models/IdxAddRISCV64Contract", "Models/IdxFindARM64", "Models/IdxFindRISCV64Contract",
     "Models/IdxFindX86_64", "Models/MsProtoPutARM64Contract", "Models/MsProtoPutRISCV64Contract",
     "Models/MsProtoPutX86_64Contract", "Models/MsPutARM64Contract", "Models/MsPutRISCV64Contract",
     "Models/MsPutX86_64Contract", "Models/OnStreamCloseARM64", "Models/OnStreamCloseRISCV64Contract",
     "Models/OnStreamCloseX86_64", "Models/PBVarint", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseRISCV64Contract", "Models/PeerReleaseX86_64Contract",
     "Models/StreamIndexRISCV64Schedule", "Models/StreamNewARM64", "Models/StreamNewX86_64",
     "Models/TopicFindX86_64", "Models/ZeroARM64", "Models/ZeroX86_64", "Proofs/Copy",
     "Proofs/CopyRISCV64Scalar", "Proofs/DwRingRISCV64Fetch", "Proofs/MplexHeaderARM64",
     "Proofs/StreamIndexRISCV64Fetch", "Proofs/TopicTidyRISCV64Steps", "Proofs/Zero",
     "Proofs/ZeroRISCV64Decode", "Reference/IdxDel", "Reference/QFin", "Reference/SeenFind",
     "Reference/StreamFree", "Reference/StreamQueue", "Requirements/ConnLiveX86_64",
     "Requirements/DwRingARM64", "Requirements/DwRingX86_64", "Requirements/GSAlloc",
     "Requirements/GSPush", "Requirements/GsProposalARM64", "Requirements/GsProposalX86_64",
     "Requirements/HeapAlloc", "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstARM64",
     "Requirements/MuxRstRISCV64", "Requirements/QStreamOfRISCV64", "Requirements/StreamIndexARM64",
     "Requirements/StreamIndexX86_64", "Requirements/StreamNew", "Requirements/StreamRemoteFin",
     "Requirements/StreamReset",),
    ("Models/CopyARM64Trace", "Models/CopyX86_64Access", "Models/GSAllocRISCV64",
     "Models/GSPushRISCV64", "Models/HeapFreeRISCV64", "Models/HeapFreeX86_64",
     "Models/IdxAddRISCV64Schedule", "Models/IdxDelARM64", "Models/IdxDelRISCV64",
     "Models/IdxDelX86_64", "Models/IdxFindARM64Contract", "Models/IdxFindRISCV64Schedule",
     "Models/IdxFindX86_64Contract", "Models/MsProtoPutRISCV64Schedule",
     "Models/MsPutRISCV64Schedule", "Models/MuxRstRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64", "Models/QFinRISCV64",
     "Models/QStreamOfRISCV64Schedule", "Models/StreamFreeARM64", "Models/StreamFreeRISCV64",
     "Models/StreamFreeX86_64", "Models/StreamNewRISCV64", "Models/StreamQueueRISCV64",
     "Models/StreamResetRISCV64", "Models/TopicFindX86_64Contract", "Models/ZeroX86_64Trace",
     "Proofs/ConnLiveX86_64", "Proofs/CopyARM64Steps", "Proofs/CopyLayout", "Proofs/CopyRISCV64Fetch",
     "Proofs/DwRingARM64", "Proofs/DwRingRISCV64Boundary", "Proofs/DwRingRISCV64Interleavings",
     "Proofs/DwRingRISCV64Steps", "Proofs/DwRingX86_64Steps", "Proofs/StreamIndexARM64",
     "Proofs/StreamIndexRISCV64Boundary", "Proofs/StreamIndexRISCV64Interleavings",
     "Proofs/StreamIndexRISCV64Steps", "Proofs/StreamIndexX86_64Steps", "Proofs/ZeroRISCV64Fetch",
     "Reference/PBVarint", "Reference/SeenDropTail", "Reference/StreamMsOut",
     "Reference/StreamMsProto", "Requirements/AllocSlotARM64Equal",
     "Requirements/AllocSlotRISCV64Equal", "Requirements/AllocSlotX86_64Equal",
     "Requirements/DwRingARM64Equal", "Requirements/DwRingRISCV64Equal",
     "Requirements/DwRingX86_64Equal", "Requirements/GsProposalARM64Equal",
     "Requirements/GsProposalRISCV64", "Requirements/GsProposalX86_64Equal", "Requirements/IdxDel",
     "Requirements/MsProtoPutARM64Equal", "Requirements/MsProtoPutX86_64Equal",
     "Requirements/MsPutARM64Equal", "Requirements/MsPutX86_64Equal",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/QFinNotify", "Requirements/StreamFree", "Requirements/StreamIndexARM64Equal",
     "Requirements/StreamIndexRISCV64Equal", "Requirements/StreamIndexX86_64Equal",
     "Requirements/StreamQueue",),
    ("Models/CopyARM64Contract", "Models/CopyX86_64Contract", "Models/HeapFreeARM64Contract",
     "Models/HeapFreeRISCV64Contract", "Models/HeapFreeX86_64Contract",
     "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract", "Models/SeenDropTailRISCV64",
     "Models/StreamMsOutRISCV64", "Models/StreamMsProtoRISCV64", "Models/StreamNewRISCV64Contract",
     "Models/TopicGetScanX86_64", "Models/ZeroARM64Trace", "Models/ZeroX86_64Contract",
     "Proofs/CopyRISCV64Branches", "Proofs/DwRingARM64Concurrency", "Proofs/DwRingRISCV64",
     "Proofs/DwRingX86_64", "Proofs/StreamIndexARM64Concurrency", "Proofs/StreamIndexRISCV64",
     "Proofs/StreamIndexX86_64", "Proofs/ZeroARM64Steps", "Reference/PBHead",
     "Reference/StreamPropose", "Requirements/GsProposalRISCV64Equal",
     "Requirements/IdxFindARM64Equal", "Requirements/IdxFindX86_64Equal",
     "Requirements/MsProtoPutRISCV64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/QFin", "Requirements/SeenDropTail",
     "Requirements/StreamMsOut", "Requirements/StreamMsProto",),
    ("Models/GSAllocARM64", "Models/GSAllocX86_64", "Models/HeapAllocARM64", "Models/HeapAllocX86_64",
     "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/StreamMsOutARM64",
     "Models/StreamMsOutX86_64", "Models/StreamMsProtoARM64", "Models/StreamMsProtoX86_64",
     "Models/StreamProposeARM64", "Models/StreamProposeRISCV64", "Models/StreamProposeX86_64",
     "Models/StreamQueueARM64", "Models/StreamQueueX86_64", "Models/StreamResetARM64",
     "Models/StreamResetX86_64", "Models/TopicGetScanX86_64Contract", "Models/ZeroARM64Contract",
     "Proofs/CopyARM64Trace", "Proofs/CopyRISCV64Memory", "Proofs/CopyX86_64Steps",
     "Proofs/DwRingARM64Equal", "Proofs/DwRingRISCV64Equal", "Proofs/DwRingX86_64Concurrency",
     "Proofs/StreamIndexARM64Equal", "Proofs/StreamIndexRISCV64Equal",
     "Proofs/StreamIndexX86_64Concurrency", "Proofs/ZeroARM64Loop", "Reference/GSRpc",
     "Reference/PBBytes", "Reference/StreamOpen", "Requirements/HeapFreeX86_64Equal",
     "Requirements/PeerEvictARM64Equal", "Requirements/PeerEvictX86_64Equal",
     "Requirements/StreamNewRISCV64Equal", "Requirements/StreamPropose",
     "Requirements/ZeroX86_64Equal",),
    ("Models/GSAllocRISCV64Contract", "Models/GSPushRISCV64Contract", "Models/GSRpcRISCV64",
     "Models/IdxDelRISCV64Contract", "Models/PBBytesARM64", "Models/PBBytesX86_64",
     "Models/QFinNotifyRISCV64Contract", "Models/StreamOpenARM64", "Models/StreamOpenRISCV64",
     "Models/StreamOpenX86_64", "Models/StreamResetARM64Contract",
     "Models/StreamResetRISCV64Contract", "Models/StreamResetX86_64Contract", "Proofs/CopyARM64Loop",
     "Proofs/CopyRISCV64Retire", "Proofs/CopyX86_64Trace", "Proofs/DwRingX86_64Equal",
     "Proofs/StreamIndexX86_64Equal", "Proofs/ZeroARM64Memory", "Proofs/ZeroX86_64Steps",
     "Reference/GSSendExt", "Reference/GSSendSub", "Reference/GossipPeerUp", "Requirements/GSRpc",
     "Requirements/HeapFreeARM64Equal", "Requirements/HeapFreeRISCV64Equal", "Requirements/PBBytes",
     "Requirements/StreamOpen", "Requirements/ZeroARM64Equal",),
    ("Models/GSAllocARM64Contract", "Models/GSAllocX86_64Contract", "Models/GSRpcRISCV64Contract",
     "Models/GSSendExtRISCV64", "Models/GSSendSubRISCV64", "Models/GossipPeerUpARM64",
     "Models/GossipPeerUpRISCV64", "Models/GossipPeerUpX86_64", "Models/HeapAllocARM64Contract",
     "Models/HeapAllocX86_64Contract", "Models/IdxDelARM64Contract", "Models/IdxDelRISCV64Schedule",
     "Models/IdxDelX86_64Contract", "Models/PBBytesARM64Contract", "Models/PBBytesX86_64Contract",
     "Models/QFinRISCV64Contract", "Proofs/CopyARM64Memory", "Proofs/CopyRISCV64RAM",
     "Proofs/CopyX86_64AccessBasic", "Proofs/ZeroARM64Repeat", "Proofs/ZeroX86_64Entry",
     "Reference/GossipOutReady", "Requirements/GSAllocRISCV64Equal",
     "Requirements/GSPushRISCV64Equal", "Requirements/GSSendExt", "Requirements/GSSendSub",
     "Requirements/GossipPeerUp", "Requirements/StreamResetARM64Equal",
     "Requirements/StreamResetRISCV64Equal", "Requirements/StreamResetX86_64Equal",),
    ("Models/GSSendExtRISCV64Contract", "Models/GSSendSubRISCV64Contract",
     "Models/GossipOutReadyRISCV64", "Models/IdxDelARM64Schedule", "Models/IdxDelX86_64Schedule",
     "Models/SeenDropTailRISCV64Contract", "Models/StreamFreeRISCV64Contract",
     "Models/StreamQueueRISCV64Contract", "Proofs/CopyARM64Finish", "Proofs/CopyRISCV64Registers",
     "Proofs/CopyX86_64Loop", "Proofs/ZeroARM64Exit", "Proofs/ZeroX86_64Guards",
     "Requirements/GSAllocARM64Equal", "Requirements/GSAllocX86_64Equal",
     "Requirements/GSRpcRISCV64Equal", "Requirements/GossipOutReady",
     "Requirements/HeapAllocARM64Equal", "Requirements/HeapAllocX86_64Equal",
     "Requirements/IdxDelRISCV64Equal", "Requirements/PBBytesARM64Equal",
     "Requirements/PBBytesX86_64Equal",),
    ("Models/StreamFreeARM64Segments", "Models/StreamFreeX86_64Segments",
     "Models/StreamNewARM64Contract", "Models/StreamNewX86_64Contract",
     "Models/StreamQueueARM64Contract", "Models/StreamQueueRISCV64Schedule",
     "Models/StreamQueueX86_64Contract", "Models/ZeroRISCV64Contract", "Proofs/CopyARM64Frame",
     "Proofs/CopyRISCV64Transfer", "Proofs/CopyX86_64Finish", "Proofs/ZeroARM64Entry",
     "Proofs/ZeroX86_64Loop", "Requirements/GSSendExtRISCV64Equal",
     "Requirements/GSSendSubRISCV64Equal", "Requirements/IdxDelARM64Equal",
     "Requirements/IdxDelX86_64Equal", "Requirements/SeenDropTailRISCV64Equal",
     "Requirements/StreamFreeRISCV64Equal",),
    ("Models/GossipOutReadyRISCV64Contract", "Models/StreamFreeARM64Contract",
     "Models/StreamFreeX86_64Contract", "Models/StreamQueueARM64Schedule",
     "Models/StreamQueueX86_64Schedule", "Proofs/CopyARM64Entry", "Proofs/CopyRISCV64Path",
     "Proofs/CopyX86_64Entry", "Proofs/ZeroARM64Finish", "Proofs/ZeroRISCV64Memory",
     "Proofs/ZeroX86_64Repeat", "Requirements/StreamNewARM64Equal",
     "Requirements/StreamNewX86_64Equal", "Requirements/StreamQueueRISCV64Equal",
     "Requirements/ZeroRISCV64Equal",),
    ("Models/StreamMsOutRISCV64Contract", "Models/StreamMsProtoRISCV64Contract",
     "Proofs/CopyARM64Validate", "Proofs/CopyRISCV64LoopTail", "Proofs/CopyRISCV64Trace",
     "Proofs/CopyX86_64Guards", "Proofs/ZeroARM64Reference", "Proofs/ZeroRISCV64Branches",
     "Proofs/ZeroRISCV64Scalar", "Proofs/ZeroX86_64Trace", "Requirements/StreamFreeARM64Equal",
     "Requirements/StreamFreeX86_64Equal", "Requirements/StreamQueueARM64Equal",
     "Requirements/StreamQueueX86_64Equal",),
    ("Models/StreamMsOutARM64Contract", "Models/StreamMsOutRISCV64Schedule",
     "Models/StreamMsOutX86_64Contract", "Models/StreamMsProtoARM64Contract",
     "Models/StreamMsProtoRISCV64Schedule", "Models/StreamMsProtoX86_64Contract",
     "Proofs/CopyARM64Plan", "Proofs/CopyRISCV64LoopMemory", "Proofs/CopyX86_64Room",
     "Proofs/ZeroARM64Frame", "Proofs/ZeroRISCV64Retire", "Proofs/ZeroX86_64Validate",),
    ("Models/StreamMsOutARM64Schedule", "Models/StreamMsOutX86_64Schedule",
     "Models/StreamMsProtoARM64Schedule", "Models/StreamMsProtoX86_64Schedule",
     "Proofs/CopyARM64Call", "Proofs/CopyRISCV64Boundary", "Proofs/CopyX86_64Validate",
     "Proofs/ZeroARM64Trace", "Proofs/ZeroRISCV64RegisterSteps", "Proofs/ZeroX86_64Dispatch",
     "Requirements/StreamMsOutRISCV64Equal", "Requirements/StreamMsProtoRISCV64Equal",),
    ("Models/StreamProposeRISCV64Contract", "Proofs/CopyARM64Locality", "Proofs/CopyRISCV64Locality",
     "Proofs/CopyX86_64Frame", "Proofs/ZeroRISCV64Boundary", "Proofs/ZeroRISCV64Path",
     "Proofs/ZeroX86_64Exit", "Requirements/StreamMsOutARM64Equal",
     "Requirements/StreamMsOutX86_64Equal", "Requirements/StreamMsProtoARM64Equal",
     "Requirements/StreamMsProtoX86_64Equal",),
    ("Models/StreamProposeARM64Contract", "Models/StreamProposeRISCV64Schedule",
     "Models/StreamProposeX86_64Contract", "Proofs/CopyARM64Schedule",
     "Proofs/CopyRISCV64LocalTransfer", "Proofs/CopyX86_64Access", "Proofs/ZeroARM64Locality",
     "Proofs/ZeroRISCV64Locality", "Proofs/ZeroRISCV64Trace", "Proofs/ZeroX86_64Finish",),
    ("Models/StreamProposeARM64Schedule", "Models/StreamProposeX86_64Schedule",
     "Proofs/CopyARM64ScheduledCall", "Proofs/CopyRISCV64LocalScalar", "Proofs/CopyX86_64Call",
     "Proofs/ZeroARM64Schedule", "Proofs/ZeroRISCV64LocalTransfer",
     "Requirements/StreamProposeRISCV64Equal",),
    ("Models/StreamOpenRISCV64Contract", "Proofs/CopyRISCV64LocalPath", "Proofs/CopyX86_64Memory",
     "Proofs/ZeroARM64Bounds", "Proofs/ZeroRISCV64LocalScalar",
     "Requirements/StreamProposeARM64Equal", "Requirements/StreamProposeX86_64Equal",),
    ("Models/StreamOpenARM64Segments", "Models/StreamOpenX86_64Segments",
     "Proofs/CopyRISCV64FramedSteps", "Proofs/CopyRISCV64Schedule", "Proofs/CopyX86_64Shadow",
     "Proofs/ZeroARM64Equal", "Proofs/ZeroRISCV64LocalPath", "Proofs/ZeroX86_64Memory",
     "Requirements/StreamOpenRISCV64Equal",),
    ("Models/GossipPeerUpRISCV64Contract", "Models/StreamOpenARM64Contract",
     "Models/StreamOpenX86_64Contract", "Proofs/CopyRISCV64Descriptor",
     "Proofs/ZeroRISCV64FramedSteps", "Proofs/ZeroRISCV64Schedule", "Proofs/ZeroX86_64Call",),
    ("Proofs/CopyRISCV64Pointers", "Proofs/ZeroRISCV64Descriptor", "Proofs/ZeroX86_64Reference",
     "Requirements/GossipPeerUpRISCV64Equal", "Requirements/StreamOpenARM64Equal",
     "Requirements/StreamOpenX86_64Equal",),
    ("Models/GossipPeerUpARM64Segments", "Models/GossipPeerUpX86_64Segments",
     "Proofs/CopyRISCV64FramedTransfer", "Proofs/CopyRISCV64Validate", "Proofs/ZeroRISCV64Iteration",
     "Proofs/ZeroX86_64Bounds", "Proofs/ZeroX86_64Frame", "Proofs/ZeroX86_64Locality",),
    ("Models/GossipPeerUpARM64Contract", "Models/GossipPeerUpX86_64Contract",
     "Proofs/CopyRISCV64Payload", "Proofs/ZeroRISCV64Repeat", "Proofs/ZeroX86_64Schedule",),
    ("Proofs/CopyRISCV64ByteLoop", "Proofs/ZeroRISCV64Dispatch", "Proofs/ZeroX86_64Claims",
     "Requirements/GossipPeerUpARM64Equal", "Requirements/GossipPeerUpX86_64Equal",),
    ("Proofs/CopyRISCV64WordLoop", "Proofs/ZeroRISCV64Finish", "Proofs/ZeroX86_64Equal",),
    ("Proofs/CopyRISCV64Execute", "Proofs/ZeroRISCV64Call",),
    ("Proofs/CopyRISCV64Call",),
    ("Proofs/CopyRISCV64Reference",),
    ("Proofs/CopyRISCV64TraceBounds", "Proofs/ZeroRISCV64Reference",),
    ("Proofs/CopyRISCV64ScheduledCall", "Proofs/ZeroRISCV64Bounds",),
    ("Proofs/ZeroRISCV64Equal",),
)
SUBMISSION = (
    ("GossipPeerUpARM64Steps", "GossipPeerUpARM64StreamCongruence", "GossipPeerUpARM64StreamFrame",
     "GossipPeerUpRISCV64AttemptMemory", "GossipPeerUpRISCV64Decode", "GossipPeerUpWords",
     "GossipPeerUpX86_64Effects", "GossipPeerUpX86_64StreamCongruence",),
    ("GossipPeerUpARM64Segments", "GossipPeerUpRISCV64Fetch", "GossipPeerUpX86_64Step0",
     "GossipPeerUpX86_64Step16", "GossipPeerUpX86_64Step32", "GossipPeerUpX86_64Step48",
     "GossipPeerUpX86_64Step64",),
    ("GossipPeerUpARM64Memory", "GossipPeerUpRISCV64Boundary", "GossipPeerUpX86_64Steps",),
    ("GossipPeerUpARM64Ranges", "GossipPeerUpRISCV64Memory", "GossipPeerUpX86_64Segments",),
    ("GossipPeerUpARM64Common", "GossipPeerUpARM64Finish", "GossipPeerUpARM64PathInspect",
     "GossipPeerUpARM64PathPlan", "GossipPeerUpARM64PathPrepare", "GossipPeerUpARM64PathPublish",
     "GossipPeerUpARM64PathResolve", "GossipPeerUpARM64PathSubmit", "GossipPeerUpARM64Start",
     "GossipPeerUpRISCV64Ops", "GossipPeerUpX86_64Memory",),
    ("GossipPeerUpARM64Attempt", "GossipPeerUpARM64Reads", "GossipPeerUpRISCV64Recorded",
     "GossipPeerUpX86_64Ranges",),
    ("GossipPeerUpARM64Indices", "GossipPeerUpARM64Wipe", "GossipPeerUpRISCV64Delta",
     "GossipPeerUpX86_64Common", "GossipPeerUpX86_64Finish", "GossipPeerUpX86_64PathInspect",
     "GossipPeerUpX86_64PathPlan", "GossipPeerUpX86_64PathPrepare", "GossipPeerUpX86_64PathPublish",
     "GossipPeerUpX86_64PathResolve", "GossipPeerUpX86_64PathSubmit", "GossipPeerUpX86_64Start",),
    ("GossipPeerUpARM64Reset", "GossipPeerUpRISCV64Frame", "GossipPeerUpX86_64Attempt",
     "GossipPeerUpX86_64Reads",),
    ("GossipPeerUpARM64Open", "GossipPeerUpRISCV64Control", "GossipPeerUpRISCV64Stack",
     "GossipPeerUpX86_64Indices", "GossipPeerUpX86_64Wipe",),
    ("GossipPeerUpARM64Verified", "GossipPeerUpRISCV64Transfer", "GossipPeerUpX86_64Reset",),
    ("GossipPeerUpARM64Bound", "GossipPeerUpRISCV64Branch", "GossipPeerUpX86_64Open",),
    ("GossipPeerUpARM64Trace", "GossipPeerUpRISCV64Ranges", "GossipPeerUpX86_64Verified",),
    ("GossipPeerUpARM64Equal", "GossipPeerUpRISCV64Finish", "GossipPeerUpRISCV64PathInspect",
     "GossipPeerUpRISCV64PathPlan", "GossipPeerUpRISCV64PathPrepare",
     "GossipPeerUpRISCV64PathPublish", "GossipPeerUpRISCV64PathResolve",
     "GossipPeerUpRISCV64PathSave", "GossipPeerUpRISCV64PathSubmit", "GossipPeerUpRISCV64Stages",
     "GossipPeerUpX86_64Bound",),
    ("GossipPeerUpRISCV64AttemptCall", "GossipPeerUpRISCV64LookupCall",
     "GossipPeerUpRISCV64ResolveCall", "GossipPeerUpRISCV64WipeCall", "GossipPeerUpX86_64Trace",),
    ("GossipPeerUpRISCV64Verify", "GossipPeerUpX86_64Equal",),
    ("GossipPeerUpRISCV64Bound",),
    ("GossipPeerUpRISCV64Safety",),
    ("GossipPeerUpRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.GossipPeerUp" then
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
    if len(prior) != 8735:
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
        filename = f"GossipPeerUp{isa}Equal"
        prefix = f"Libp2p.GossipPeerUp.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="gossip-peer-up-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
