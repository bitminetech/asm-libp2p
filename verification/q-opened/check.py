#!/usr/bin/env python3
"""Check the QUIC stream-opened actions Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/q-opened")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "605af9e0bd0086a4023b3e4946974857a031b436"
PRIOR_CANDIDATE = "5c6e90dcc83b0b696cb4ae5f1d029dfea42b24c1"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("AllocSlotRISCV64Decode", "AllocSlotRISCV64Interleavings", "AllocSlotReference",
     "AllocSlotX86_64Steps", "BehaviourPenaltyRISCV64Decode", "CheckAddrRISCV64Decode",
     "GSAllocARM64Steps", "GSAllocRISCV64Decode", "GSAllocReference", "GSPushFields",
     "GSPushRISCV64Decode", "GSRpcRISCV64Decode", "GSSendSubRISCV64Decode",
     "GossipOutReadyRISCV64Decode", "GsProposalARM64Steps", "GsProposalRISCV64Decode",
     "HeapAllocARM64Steps", "HeapAllocReference", "HeapFreeARM64Steps", "HeapFreeMetadata",
     "HeapFreeRISCV64Decode", "HeapFreeRISCV64Unique", "IdLessRISCV64Decode",
     "IdLessRISCV64Interleavings", "IdxAddARM64Steps", "IdxAddRISCV64Decode",
     "IdxAddRISCV64Interleavings", "IdxAddReduction", "IdxDelRISCV64Decode", "IdxFindLayout",
     "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "ListOutboundRISCV64Decode", "MsProtoPutRISCV64Decode",
     "MsProtoPutRISCV64Interleavings", "MsProtoPutReference", "MsPutRISCV64Decode",
     "MsPutRISCV64Interleavings", "MsPutReference", "MsPutX86_64Steps", "MuxRstARM64Steps",
     "MuxRstRISCV64Decode", "MuxRstRISCV64Interleavings", "MuxRstRISCV64RAM",
     "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference",
     "OnStreamCloseX86_64Steps", "PeerConnsRISCV64Decode", "PeerEvictARM64Steps",
     "PeerEvictReference", "PeerEvictX86_64Steps", "PeerOtherX86_64Steps", "PeerReleaseReference",
     "QConnOfARM64Steps", "QConnOfRISCV64Decode", "QConnOfRISCV64Interleavings", "QConnOfX86_64Steps",
     "QEventARM64Steps", "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QEventX86_64Steps",
     "QFinRISCV64Decode", "QResetRISCV64Decode", "QStreamBindARM64Steps", "QStreamBindRISCV64Decode",
     "QStreamBindRISCV64Interleavings", "QStreamBindRISCV64RAM", "QStreamBindX86_64Steps",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "SeenDropTailRISCV64Decode", "ShellLayoutRISCV64Decode", "ShellLayoutReference",
     "StreamAbortRISCV64Decode", "StreamFreeARM64Timing", "StreamFreeRISCV64Decode",
     "StreamFreeRISCV64Timing", "StreamFreeReference", "StreamMsOutARM64Steps",
     "StreamMsOutRISCV64Decode", "StreamMsProtoARM64Steps", "StreamMsProtoRISCV64Decode",
     "StreamNewARM64Timing", "StreamNewRISCV64Decode", "StreamNewRISCV64Timing",
     "StreamNewX86_64Timing", "StreamOpenRISCV64Decode", "StreamOpenWords", "StreamProposeARM64Steps",
     "StreamProposeRISCV64Decode", "StreamQueueARM64Steps", "StreamQueueRISCV64Decode",
     "StreamRemoteFinReference", "StreamResetARM64Steps", "StreamResetRISCV64Decode",
     "StreamResetX86_64Steps",),
    ("AllocSlotRISCV64Fetch", "AllocSlotRISCV64Steps", "AllocSlotX86_64Locality",
     "AllocSlotX86_64Segments", "BehaviourPenaltyRISCV64Fetch", "CheckAddrRISCV64Fetch",
     "GSAllocARM64Segments", "GSAllocRISCV64Fetch", "GSAllocRISCV64Unique", "GSAllocX86_64Effects",
     "GSPushRISCV64Fetch", "GSPushRISCV64Unique", "GSRpcRISCV64Fetch", "GSSendSubRISCV64Fetch",
     "GossipOutReadyRISCV64Fetch", "GsProposalARM64Concurrency", "GsProposalARM64Serial",
     "GsProposalRISCV64Fetch", "HeapAllocARM64Segments", "HeapAllocX86_64Effects",
     "HeapFreeARM64Segments", "HeapFreeFields", "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch",
     "IdxAddARM64Frame", "IdxAddRISCV64Fetch", "IdxAddRISCV64Steps", "IdxDelRISCV64Fetch",
     "IdxDelRISCV64Unique", "IdxDelReference", "IdxDelX86_64Effects", "IdxFindBounds",
     "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "McSentX86_64Steps",
     "MsProtoPutRISCV64Fetch", "MsProtoPutRISCV64Steps", "MsPutRISCV64Fetch", "MsPutRISCV64Steps",
     "MuxRstARM64", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps",
     "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "QConnOfARM64", "QConnOfARM64Concurrency", "QConnOfRISCV64Fetch",
     "QConnOfX86_64", "QConnOfX86_64Concurrency", "QEventARM64", "QEventARM64Concurrency",
     "QEventRISCV64Fetch", "QEventX86_64", "QFinRISCV64Fetch", "QResetX86_64Steps",
     "QStreamBindARM64", "QStreamBindARM64Concurrency", "QStreamBindRISCV64Fetch",
     "QStreamBindX86_64", "QStreamBindX86_64Concurrency", "QStreamOfRISCV64Fetch",
     "SeenDropTailRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",
     "ShellLayoutRISCV64Steps", "StreamAbortRISCV64Fetch", "StreamAbortX86_64Steps",
     "StreamFreeRISCV64Fetch", "StreamMsOutARM64Segments", "StreamMsOutRISCV64Fetch",
     "StreamMsProtoARM64Segments", "StreamMsProtoRISCV64Fetch", "StreamNewRISCV64Fetch",
     "StreamNewReference", "StreamNewX86_64Steps", "StreamOpenRISCV64Fetch",
     "StreamProposeARM64Segments", "StreamProposeRISCV64Fetch", "StreamQueueARM64Segments",
     "StreamQueueRISCV64Fetch", "StreamQueueX86_64Effects", "StreamResetARM64Segments",
     "StreamResetRISCV64Fetch", "StreamResetRISCV64Unique", "StreamResetX86_64Segments",),
    ("AllocSlotARM64Steps", "AllocSlotRISCV64RAM", "AllocSlotX86_64Memory", "AllocSlotX86_64Schedule",
     "BehaviourPenaltyRISCV64Retire", "CheckAddrRISCV64Steps", "GSAllocX86_64Part0",
     "GSAllocX86_64Part1", "GSAllocX86_64Part2", "GsProposalARM64Equal", "GsProposalRISCV64Scalar",
     "HeapAllocX86_64Part0", "HeapAllocX86_64Part1", "HeapAllocX86_64Part2", "HeapFreeWords",
     "HeapFreeX86_64Effect", "IdLessRISCV64Boundary", "IdxAddRISCV64RAM", "IdxDelBounds",
     "IdxDelX86_64Part0", "IdxDelX86_64Part1", "IdxDelX86_64Part2", "IdxFindARM64Steps",
     "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop", "IdxFindX86_64Schedule",
     "ListOutboundRISCV64Steps", "MsProtoPutARM64Steps", "MsProtoPutRISCV64RAM", "MsPutARM64Steps",
     "MsPutRISCV64RAM", "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps",
     "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready", "PeerConnsRISCV64RAM",
     "PeerReleaseARM64Steps", "QConnOfARM64Equal", "QConnOfRISCV64Boundary", "QConnOfRISCV64Steps",
     "QConnOfX86_64Equal", "QEventARM64Equal", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QEventX86_64Concurrency", "QResetX86_64Setup", "QStreamBindARM64Equal",
     "QStreamBindRISCV64Boundary", "QStreamBindRISCV64Steps", "QStreamBindX86_64Equal",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "StreamAbortX86_64Segments",
     "StreamMsOutRISCV64Unique", "StreamMsProtoRISCV64Unique", "StreamNewWrites",
     "StreamNewX86_64Segments", "StreamProposeRISCV64Unique", "StreamQueueRISCV64Unique",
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
     "MsProtoPutARM64Schedule", "MsProtoPutRISCV64Boundary", "MsPutARM64Frame", "MsPutARM64Schedule",
     "MsPutRISCV64Boundary", "MuxRstRISCV64Support", "OnStreamCloseARM64Frame",
     "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QConnOfRISCV64Support", "QEventRISCV64Support", "QEventX86_64Equal", "QFinRISCV64Boundary",
     "QResetARM64Call", "QResetRISCV64Fetch", "QStreamBindRISCV64", "QStreamOfRISCV64Support",
     "SeenDropTailReference", "SeenFindTransport", "StreamAbortARM64Steps",
     "StreamAbortRISCV64Boundary", "StreamFreeARM64Steps", "StreamFreeRISCV64Boundary",
     "StreamNewARM64Steps", "StreamNewRISCV64Boundary", "StreamOpenARM64Steps",
     "StreamOpenRISCV64Boundary", "StreamQueueX86_64Segments", "StreamResetFields",
     "StreamResetRISCV64Boundary",),
    ("AllocSlotARM64Memory", "AllocSlotRISCV64Locality", "AllocSlotX86_64Visit", "GSAllocRISCV64Safe",
     "GSAllocX86_64Segments", "GSRpcWords", "GsProposalRISCV64Locality", "HeapAllocX86_64Segments",
     "HeapFreeX86_64Steps", "IdxAddRISCV64Locality", "IdxDelARM64Segments", "IdxDelX86_64Segments",
     "IdxFindARM64Loop", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse",
     "KeepOutboundRISCV64Boundary", "MsProtoPutARM64Loop", "MsProtoPutRISCV64Locality",
     "MsPutARM64Loop", "MsPutRISCV64Locality", "OnStreamCloseARM64Ready",
     "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop", "QConnOfRISCV64", "QEventRISCV64",
     "QResetARM64Setup", "QResetRISCV64Boundary", "QResetX86_64Call", "QStreamBindRISCV64Equal",
     "SeenDropTailRISCV64Boundary", "SeenDropTailTransport", "StreamAbortARM64Segments",
     "StreamAbortReference", "StreamFreeARM64Segments", "StreamMsOutRISCV64Boundary",
     "StreamMsProtoRISCV64Boundary", "StreamNewARM64Segments", "StreamOpenARM64Segments",
     "StreamProposeRISCV64Boundary", "StreamQueueRISCV64Boundary", "StreamQueueReference",
     "StreamResetView",),
    ("AllocSlotARM64Clear", "AllocSlotRISCV64Path", "AllocSlotX86_64Loop", "GSRpcEdits",
     "GSRpcLimits", "GsProposalRISCV64Memory", "HeapFreeX86_64Segments", "IdxAddRISCV64Path",
     "IdxFindARM64Bytes", "IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar",
     "MsProtoPutARM64Call", "MsProtoPutRISCV64Path", "MsPutARM64Call", "MsPutRISCV64Path",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "QConnOfRISCV64Equal", "QEventRISCV64Equal",
     "QResetARM64Return", "QResetRISCV64Locality", "QResetX86_64ReturnMemory", "StreamMsOutReference",
     "StreamMsProtoReference", "StreamQueueInputs", "StreamResetTrailer",),
    ("AllocSlotARM64Visit", "AllocSlotRISCV64Observations", "AllocSlotRISCV64Scalar",
     "AllocSlotX86_64Call", "GSSendExtWords", "GSSendSubWords", "GsProposalRISCV64Path",
     "IdxAddRISCV64Scalar", "IdxFindARM64Traverse", "IdxFindRISCV64Observations",
     "IdxFindRISCV64Scalar", "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "MsProtoPutARM64Equal",
     "MsProtoPutRISCV64Observations", "MsProtoPutRISCV64Scalar", "MsPutARM64Equal",
     "MsPutRISCV64Observations", "MsPutRISCV64Scalar", "OnStreamCloseRISCV64Observations",
     "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal", "QResetARM64Serial", "QResetRISCV64Setup",
     "QResetX86_64Return", "StreamMsOutCodec", "StreamMsProtoCodec", "StreamProposeReference",),
    ("AllocSlotARM64Loop", "AllocSlotRISCV64Ops", "AllocSlotX86_64Equal", "GSSendSubSpan",
     "GossipOutReadyReference", "GsProposalRISCV64Steps", "IdxFindARM64Call", "IdxFindRISCV64Ops",
     "KeepOutboundRISCV64Access", "MsProtoPutRISCV64Branches", "MsProtoPutRISCV64Ops",
     "MsPutRISCV64Branches", "MsPutRISCV64Ops", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory",
     "PeerEvictX86_64Memory", "QResetARM64Concurrency", "QResetRISCV64Prefix", "QResetX86_64Locality",
     "QResetX86_64Serial",),
    ("AllocSlotARM64Call", "AllocSlotRISCV64Store", "GSAllocARM64Memory", "GSAllocRISCV64Memory",
     "GSPushRISCV64Memory", "GSRpcRISCV64Memory", "GSSendSubRISCV64Memory",
     "GossipOutReadyRISCV64Memory", "GsProposalRISCV64Schedule", "HeapAllocARM64Memory",
     "HeapFreeARM64Memory", "HeapFreeRISCV64Memory", "IdxDelARM64Memory", "IdxDelRISCV64Memory",
     "IdxDelX86_64Memory", "IdxFindARM64Equal", "KeepOutboundRISCV64Memory", "MsProtoPutRISCV64Store",
     "MsPutRISCV64Store", "OnStreamCloseRISCV64Return", "PeerEvictARM64Setup", "PeerEvictX86_64Setup",
     "QFinRISCV64Ops", "QResetARM64Properties", "QResetRISCV64Call", "QResetX86_64Schedule",
     "SeenDropTailRISCV64Memory", "StreamAbortRISCV64Memory", "StreamFreeRISCV64Memory",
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
     "PeerEvictX86_64Visit", "QResetARM64Equal", "QResetRISCV64Reserve", "QResetX86_64Properties",
     "SeenDropTailRISCV64Ops", "StreamAbortRISCV64Ops", "StreamFreeRISCV64Ops",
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
     "PeerEvictARM64Dispatch", "QResetRISCV64Invoke", "QResetRISCV64Schedule", "QResetX86_64Equal",
     "SeenDropTailRISCV64Recorded", "StreamAbortRISCV64Recorded", "StreamFreeRISCV64Recorded",
     "StreamMsOutRISCV64Recorded", "StreamMsProtoRISCV64Recorded", "StreamNewRISCV64Recorded",
     "StreamOpenRISCV64Recorded", "StreamProposeRISCV64Recorded", "StreamQueueRISCV64Recorded",
     "StreamResetRISCV64Recorded",),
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
     "MsProtoPutRISCV64Setup", "MsPutRISCV64Setup", "PeerEvictARM64Call", "QResetRISCV64Branch",
     "QResetRISCV64ReturnMemory", "SeenDropTailRISCV64Branch", "StreamAbortRISCV64Delta",
     "StreamFreeRISCV64Delta", "StreamNewRISCV64Delta", "StreamOpenRISCV64Delta",
     "StreamQueueRISCV64Branch", "StreamResetRISCV64Branch",),
    ("AllocSlotRISCV64Loop", "GSAllocX86_64Equal", "HeapAllocX86_64Equal", "HeapFreeARM64Equal",
     "HeapFreeRISCV64Loop", "HeapFreeX86_64Walk", "IdxDelARM64Hash", "IdxDelRISCV64Loads",
     "IdxDelX86_64Hash", "MsProtoPutRISCV64Call", "MsPutRISCV64Call", "PeerEvictARM64Finish",
     "QResetRISCV64Finish", "StreamQueueRISCV64Control",),
    ("AllocSlotRISCV64Call", "HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1",
     "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00",
     "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11",
     "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0",
     "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0",
     "HeapFreeRISCV64Top1", "HeapFreeX86_64Equal", "IdxDelARM64Start", "IdxDelRISCV64Intact",
     "IdxDelX86_64Start", "MsProtoPutRISCV64Equal", "MsPutRISCV64Equal", "PeerEvictARM64Safety",
     "QResetRISCV64Serial", "StreamResetARM64Memory",),
    ("AllocSlotRISCV64Equal", "GSAllocRISCV64Ready", "HeapFreeRISCV64Walk", "IdxDelARM64Probe",
     "IdxDelRISCV64Control", "IdxDelX86_64Probe", "PeerEvictARM64Equal", "QResetRISCV64Properties",
     "StreamResetARM64Setup", "StreamResetX86_64Memory",),
    ("GSAllocRISCV64Control", "HeapFreeRISCV64Finish", "IdxDelARM64Occupied", "IdxDelRISCV64Frame",
     "IdxDelX86_64Occupied", "QResetRISCV64Equal", "StreamNewARM64Memory", "StreamResetARM64Call",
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
     "IdxDelX86_64Move", "StreamAbortARM64Memory", "StreamFreeARM64Memory", "StreamNewARM64Select",
     "StreamResetRISCV64Frame", "StreamResetX86_64Restore",),
    ("GSPushRISCV64Finish", "GSPushRISCV64Transfer", "GSRpcRISCV64Frame", "GSRpcRISCV64Unique",
     "IdxDelARM64Sides", "IdxDelRISCV64Probe", "IdxDelX86_64Sides", "StreamAbortARM64Check",
     "StreamFreeARM64Return", "StreamFreeARM64Start", "StreamNewARM64Owner", "StreamNewARM64Ready",
     "StreamResetRISCV64Setup", "StreamResetX86_64Equal",),
    ("GSPushRISCV64Nested", "GSRpcRISCV64Control", "GSRpcRISCV64Delta", "GSRpcRISCV64Transfer",
     "IdxDelARM64Choose", "IdxDelRISCV64Advance", "IdxDelRISCV64Move", "IdxDelRISCV64Occupied",
     "IdxDelX86_64Choose", "StreamAbortARM64Failed", "StreamAbortARM64Full", "StreamAbortARM64Hidden",
     "StreamAbortARM64Other", "StreamAbortARM64Protocol", "StreamAbortARM64Remote",
     "StreamAbortARM64Reset", "StreamAbortARM64Short", "StreamAbortX86_64Memory",
     "StreamFreeARM64Calls", "StreamNewARM64OwnerIndex", "StreamResetRISCV64Transfer",),
    ("GSPushRISCV64Control", "GSRpcRISCV64Byte", "GSRpcRISCV64Spills", "IdxDelARM64Traverse",
     "IdxDelRISCV64Sides", "IdxDelX86_64Traverse", "StreamAbortARM64Pending",
     "StreamAbortX86_64Check", "StreamFreeARM64Work", "StreamNewARM64OwnerProduct",
     "StreamResetRISCV64Test",),
    ("GSPushRISCV64Read", "GSRpcRISCV64Nested", "GSRpcRISCV64Read", "GSRpcRISCV64Shifts",
     "IdxDelARM64Verify", "IdxDelRISCV64Choose", "IdxDelX86_64Verify", "StreamAbortARM64Verify",
     "StreamAbortX86_64Failed", "StreamAbortX86_64Full", "StreamAbortX86_64Hidden",
     "StreamAbortX86_64Other", "StreamAbortX86_64Protocol", "StreamAbortX86_64Remote",
     "StreamAbortX86_64Reset", "StreamAbortX86_64Short", "StreamFreeARM64Nested",
     "StreamNewARM64Populate", "StreamResetRISCV64Enter", "StreamResetRISCV64Finish",),
    ("GSPushRISCV64Tag", "GSRpcRISCV64Held", "IdxDelARM64Equal", "IdxDelRISCV64Traverse",
     "IdxDelX86_64Equal", "StreamAbortARM64Equal", "StreamAbortX86_64Pending",
     "StreamFreeARM64Record", "StreamNewARM64Index", "StreamResetRISCV64Nested",
     "StreamResetRISCV64Trailer",),
    ("GSPushRISCV64Peer", "GSRpcRISCV64Check", "GSRpcRISCV64Finish", "GSRpcRISCV64Inner",
     "GSRpcRISCV64Key", "GSRpcRISCV64Lengths", "GSRpcRISCV64Outer", "GSRpcRISCV64Reserve",
     "GSRpcRISCV64Start", "IdxDelRISCV64Verify", "StreamAbortX86_64Verify", "StreamFreeARM64Gossip",
     "StreamFreeARM64Next", "StreamFreeARM64Owner", "StreamFreeARM64Restore", "StreamNewARM64Connect",
     "StreamQueueARM64Memory", "StreamQueueX86_64Memory", "StreamResetRISCV64Call",
     "StreamResetRISCV64Exit",),
    ("GSPushRISCV64Size", "GSRpcRISCV64Before", "GSRpcRISCV64Emit", "IdxDelRISCV64Footprint",
     "IdxDelRISCV64Safe", "StreamAbortX86_64Equal", "StreamFreeARM64Complete",
     "StreamMsOutARM64Buffer", "StreamMsProtoARM64Buffer", "StreamNewARM64Back",
     "StreamQueueARM64Start", "StreamQueueX86_64Start", "StreamResetRISCV64Equal",),
    ("GSPushRISCV64Gates", "GSRpcRISCV64Phase", "IdxDelRISCV64Equal", "StreamAbortRISCV64Frame",
     "StreamFreeARM64Bound", "StreamFreeRISCV64Frame", "StreamNewARM64Verify",
     "StreamNewRISCV64Frame", "StreamOpenRISCV64Frame", "StreamQueueARM64Alloc",
     "StreamQueueX86_64Alloc",),
    ("GSPushRISCV64Chunk", "GSPushRISCV64Release", "GSRpcRISCV64Safety", "SeenDropTailRISCV64Start",
     "StreamAbortRISCV64Control", "StreamFreeARM64Equal", "StreamFreeRISCV64Control",
     "StreamFreeRISCV64Stack", "StreamNewARM64Bound", "StreamNewRISCV64Control",
     "StreamNewRISCV64Stack", "StreamOpenRISCV64Control", "StreamQueueARM64Saved",
     "StreamQueueX86_64Saved",),
    ("GSPushRISCV64Attach", "GSRpcRISCV64Equal", "SeenDropTailRISCV64Enter",
     "StreamAbortRISCV64Transfer", "StreamFreeRISCV64Transfer", "StreamNewARM64Equal",
     "StreamNewRISCV64Prefix", "StreamNewRISCV64Restore", "StreamNewRISCV64Transfer",
     "StreamOpenRISCV64Transfer", "StreamQueueARM64Check", "StreamQueueX86_64Check",),
    ("GSPushRISCV64Call", "StreamAbortRISCV64Start", "StreamFreeRISCV64Start",
     "StreamNewRISCV64Branch", "StreamQueueARM64Prepare", "StreamQueueRISCV64Frame",
     "StreamQueueX86_64Prepare",),
    ("GSPushRISCV64Safety", "StreamAbortRISCV64Called", "StreamAbortRISCV64Restore",
     "StreamFreeRISCV64Calls", "StreamNewRISCV64Start", "StreamQueueARM64Commit",
     "StreamQueueRISCV64Calls", "StreamQueueX86_64Commit",),
    ("GSPushRISCV64Equal", "StreamAbortRISCV64Conclude", "StreamAbortRISCV64Failed",
     "StreamAbortRISCV64Full", "StreamAbortRISCV64Hidden", "StreamAbortRISCV64Other",
     "StreamAbortRISCV64Protocol", "StreamAbortRISCV64Remote", "StreamAbortRISCV64Reset",
     "StreamAbortRISCV64Short", "StreamNewRISCV64Changes", "StreamQueueARM64Copy",
     "StreamQueueRISCV64Entry", "StreamQueueRISCV64Start", "StreamQueueX86_64Copy",),
    ("GSSendSubRISCV64Frame", "GSSendSubRISCV64Unique", "StreamAbortRISCV64Equal",
     "StreamNewRISCV64Lookup", "StreamQueueARM64Loop", "StreamQueueRISCV64Alloc",
     "StreamQueueX86_64Loop",),
    ("GSSendSubRISCV64Control", "GSSendSubRISCV64Delta", "StreamNewRISCV64Test",
     "StreamQueueARM64Success", "StreamQueueRISCV64After", "StreamQueueX86_64Success",),
    ("GSSendSubRISCV64Byte", "GSSendSubRISCV64Spills", "GSSendSubRISCV64Transfer",
     "GossipOutReadyRISCV64Delta", "StreamNewRISCV64Ready", "StreamQueueARM64Finish",
     "StreamQueueRISCV64Stack", "StreamQueueX86_64Finish",),
    ("GSSendSubRISCV64Nested", "GSSendSubRISCV64Shifts", "StreamNewRISCV64Owner",
     "StreamQueueARM64Equal", "StreamQueueRISCV64Byte", "StreamQueueRISCV64Check",
     "StreamQueueX86_64Equal",),
    ("GSSendSubRISCV64Congruence", "StreamMsOutARM64Memory", "StreamMsProtoARM64Memory",
     "StreamNewRISCV64Connect", "StreamNewRISCV64Index", "StreamNewRISCV64Populate",
     "StreamNewX86_64Memory", "StreamQueueRISCV64Inspect",),
    ("GSSendSubRISCV64Held", "StreamMsOutARM64Start", "StreamMsProtoARM64Start",
     "StreamNewRISCV64Back", "StreamNewX86_64Frame", "StreamQueueRISCV64Attach",),
    ("GSSendSubRISCV64ByteRead", "GSSendSubRISCV64Finish", "GSSendSubRISCV64Inner",
     "GSSendSubRISCV64Outer", "GSSendSubRISCV64Resume", "GSSendSubRISCV64Start",
     "StreamMsOutARM64Encoded", "StreamMsProtoARM64Encoded", "StreamNewRISCV64Finish",
     "StreamNewX86_64Reads", "StreamQueueRISCV64Commit",),
    ("GSSendSubRISCV64Check", "GSSendSubRISCV64Emit", "GSSendSubRISCV64Lengths",
     "StreamMsOutARM64Packed", "StreamMsProtoARM64Packed", "StreamNewRISCV64Conclude",
     "StreamNewX86_64Start", "StreamQueueRISCV64Copy",),
    ("GSSendSubRISCV64Before", "GSSendSubRISCV64Fill", "GSSendSubRISCV64Read",
     "StreamMsOutARM64Encoder", "StreamMsProtoARM64Encoder", "StreamNewRISCV64Bound",
     "StreamNewX86_64Return", "StreamNewX86_64Select", "StreamQueueRISCV64Loop",),
    ("GSSendSubRISCV64Bound", "GSSendSubRISCV64Write", "StreamMsOutARM64Middle",
     "StreamMsProtoARM64Middle", "StreamNewRISCV64Equal", "StreamNewX86_64Owner",
     "StreamNewX86_64Ready", "StreamQueueRISCV64Success",),
    ("GSSendSubRISCV64Copy", "GSSendSubRISCV64Safety", "StreamMsOutARM64Queue",
     "StreamMsProtoARM64Queue", "StreamNewX86_64Populate", "StreamQueueRISCV64Finish",),
    ("GSSendSubRISCV64CopyRun", "StreamMsOutARM64Finish", "StreamMsProtoARM64Finish",
     "StreamNewX86_64Index", "StreamQueueRISCV64Equal",),
    ("GSSendSubRISCV64Options", "StreamMsOutARM64Equal", "StreamMsOutRISCV64Frame",
     "StreamMsProtoARM64Equal", "StreamMsProtoRISCV64Frame", "StreamNewX86_64Connect",),
    ("GSSendSubRISCV64Queue", "StreamMsOutRISCV64Calls", "StreamMsProtoRISCV64Calls",
     "StreamNewX86_64Back", "StreamProposeARM64Memory",),
    ("GSSendSubRISCV64Send", "StreamMsOutRISCV64Buffer", "StreamMsProtoRISCV64Buffer",
     "StreamNewX86_64Verify", "StreamProposeARM64Start",),
    ("GSSendSubRISCV64Body", "StreamMsOutRISCV64Stack", "StreamMsProtoRISCV64Stack",
     "StreamNewX86_64Bound", "StreamProposeARM64App", "StreamProposeARM64Select",),
    ("GSSendSubRISCV64Equal", "StreamMsOutRISCV64Queue", "StreamMsOutRISCV64Start",
     "StreamMsProtoRISCV64Queue", "StreamMsProtoRISCV64Start", "StreamNewX86_64Equal",
     "StreamProposeARM64Encoder",),
    ("GossipOutReadyRISCV64Frame", "StreamMsOutRISCV64Encoder", "StreamMsProtoRISCV64Encoder",
     "StreamProposeARM64Middle",),
    ("GossipOutReadyRISCV64Control", "GossipOutReadyRISCV64Saved", "StreamMsOutRISCV64Middle",
     "StreamMsProtoRISCV64Middle", "StreamProposeARM64Queue",),
    ("GossipOutReadyRISCV64Transfer", "StreamMsOutRISCV64Finish", "StreamMsProtoRISCV64Finish",
     "StreamProposeARM64Finish",),
    ("GossipOutReadyRISCV64Flags", "StreamMsOutRISCV64Equal", "StreamMsProtoRISCV64Equal",
     "StreamProposeARM64Equal",),
    ("StreamFreeRISCV64Branch", "StreamOpenARM64Calls", "StreamProposeRISCV64Frame",),
    ("StreamFreeRISCV64Gossip", "StreamFreeRISCV64Next", "StreamFreeRISCV64Owner",
     "StreamFreeRISCV64Retire", "StreamFreeRISCV64Return", "StreamOpenARM64Stable",
     "StreamProposeRISCV64Calls",),
    ("StreamFreeRISCV64Complete", "StreamProposeRISCV64Control",),
    ("StreamFreeRISCV64Bound", "StreamProposeRISCV64Start",),
    ("StreamFreeRISCV64Equal", "StreamProposeRISCV64App", "StreamProposeRISCV64Select",),
    ("StreamProposeRISCV64Child", "StreamProposeRISCV64Encoder",),
    ("StreamProposeRISCV64Middle",),
    ("StreamProposeRISCV64Queue",),
    ("StreamProposeRISCV64Finish",),
    ("StreamProposeRISCV64Equal",),
    ("StreamOpenRISCV64Calls",),
    ("StreamOpenRISCV64Bound",),
    ("StreamOpenRISCV64Child",),
)
EXPECTED = (
    ("Models/AllocSlotRISCV64", "Models/CheckAddrRISCV64", "Models/HandleARM64",
     "Models/HandleX86_64", "Models/IdxAddRISCV64", "Models/IdxFindRISCV64",
     "Models/MplexHeaderX86_64", "Models/MsProtoPutRISCV64", "Models/MsPutRISCV64",
     "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64",
     "Models/PeerReleaseRISCV64", "Models/QConnOfRISCV64", "Models/QEventARM64",
     "Models/QEventX86_64", "Models/QResetRISCV64", "Models/QStreamBindRISCV64",
     "Models/QStreamOfRISCV64", "Models/RISCV64FFlags", "Models/ShellSizeRISCV64Call",
     "Models/StreamRISCV64", "Models/TopicTidyRISCV64", "Models/VarintPutARM64",
     "Proofs/HandleRISCV64Boundary", "Proofs/HandleRISCV64Interleavings", "Proofs/HandleReference",
     "Proofs/ShellSizeRISCV64Scalar", "Proofs/SlotARM64", "Reference/AllocSlot",
     "Reference/AppStream", "Reference/CheckAddr", "Reference/Conn", "Reference/GsProposal",
     "Reference/GsReady", "Reference/Hash", "Reference/HeapFree", "Reference/IdLess",
     "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs", "Reference/McSent",
     "Reference/MplexHeader", "Reference/MsProtoPut", "Reference/MsPut", "Reference/MuxRst",
     "Reference/PBSize", "Reference/PeerOther", "Reference/PeerRelease", "Reference/QReset",
     "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellConnEvent",
     "Reference/ShellEvent", "Reference/ShellLayout", "Reference/StreamIndex", "Reference/TopicTidy",
     "Requirements/QEventRISCV64Equal", "Requirements/SlotARM64Equal", "Requirements/SlotRISCV64",
     "Requirements/SlotX86_64",),
    ("Models/AllocSlotARM64", "Models/AllocSlotRISCV64Contract", "Models/AllocSlotX86_64",
     "Models/BehaviourPenaltyRISCV64", "Models/ConnHandleX86_64", "Models/GsProposalARM64",
     "Models/IdxAddARM64", "Models/McSentX86_64", "Models/MplexHeaderARM64", "Models/MsProtoPutARM64",
     "Models/MsPutARM64", "Models/MsPutX86_64", "Models/MuxRstARM64", "Models/MuxRstRISCV64RAM",
     "Models/PeerOtherX86_64", "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64",
     "Models/QResetARM64", "Models/QResetX86_64", "Models/QStreamBindARM64",
     "Models/QStreamBindRISCV64RAM", "Models/QStreamBindX86_64", "Models/SlotRISCV64Schedule",
     "Models/StreamX86_64", "Proofs/ConnHandleReference", "Proofs/HandleX86_64Steps",
     "Proofs/MplexHeader", "Proofs/ShellSizeRISCV64Boundary", "Proofs/SlotARM64Concurrency",
     "Proofs/SlotRISCV64Boundary", "Proofs/SlotX86_64", "Proofs/StreamIndexReference",
     "Proofs/StreamRISCV64Decode", "Proofs/TopicTidyRISCV64Decode", "Reference/GSAlloc",
     "Reference/GSPush", "Reference/HeapAlloc", "Reference/IdxFind", "Reference/OnStreamClose",
     "Reference/PeerEvict", "Reference/QConnBind", "Reference/QStreamOf", "Reference/SeenTail",
     "Reference/StreamFailed", "Reference/StreamNew", "Reference/StreamRemoteFin",
     "Reference/StreamReset", "Reference/TopicFind", "Requirements/HandleARM64",
     "Requirements/HandleX86_64", "Requirements/HeapFree", "Requirements/IdLessRISCV64",
     "Requirements/QEventARM64", "Requirements/QEventX86_64", "Requirements/QResetRISCV64",
     "Requirements/SlotX86_64Equal", "Requirements/StreamRISCV64",),
    ("Models/AllocSlotARM64Contract", "Models/AllocSlotRISCV64Schedule",
     "Models/AllocSlotX86_64Contract", "Models/ConnHandleARM64", "Models/GsProposalRISCV64",
     "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract",
     "Models/IdxAddRISCV64Contract", "Models/IdxFindARM64", "Models/IdxFindRISCV64Contract",
     "Models/IdxFindX86_64", "Models/MsProtoPutARM64Contract", "Models/MsProtoPutRISCV64Contract",
     "Models/MsPutARM64Contract", "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/StreamARM64", "Models/StreamNewARM64",
     "Models/StreamNewX86_64", "Models/TopicFindX86_64", "Proofs/HandleARM64Steps",
     "Proofs/MplexHeaderARM64", "Proofs/MplexHeaderX86_64", "Proofs/SlotARM64Equal",
     "Proofs/SlotRISCV64Interleavings", "Proofs/SlotX86_64Concurrency", "Proofs/StreamRISCV64Fetch",
     "Proofs/TopicTidyRISCV64Steps", "Reference/IdxDel", "Reference/QConnOf", "Reference/QFin",
     "Reference/SeenFind", "Reference/StreamAbort", "Reference/StreamFree", "Reference/StreamQueue",
     "Requirements/GSAlloc", "Requirements/GSPush", "Requirements/GsProposalARM64",
     "Requirements/HandleARM64Equal", "Requirements/HandleX86_64Equal", "Requirements/HeapAlloc",
     "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstARM64", "Requirements/MuxRstRISCV64",
     "Requirements/QEventARM64Equal", "Requirements/QEventX86_64Equal",
     "Requirements/QResetRISCV64Equal", "Requirements/QStreamBindARM64",
     "Requirements/QStreamBindRISCV64", "Requirements/QStreamBindX86_64",
     "Requirements/QStreamOfRISCV64", "Requirements/SlotRISCV64Equal", "Requirements/StreamNew",
     "Requirements/StreamRemoteFin", "Requirements/StreamReset", "Requirements/StreamX86_64",),
    ("Models/GSAllocRISCV64", "Models/GSPushRISCV64", "Models/HeapFreeRISCV64",
     "Models/HeapFreeX86_64", "Models/IdxAddRISCV64Schedule", "Models/IdxDelARM64",
     "Models/IdxDelRISCV64", "Models/IdxDelX86_64", "Models/IdxFindARM64Contract",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract",
     "Models/MsProtoPutRISCV64Schedule", "Models/MsPutRISCV64Schedule",
     "Models/MuxRstRISCV64Schedule", "Models/OnStreamCloseARM64Contract",
     "Models/OnStreamCloseRISCV64Schedule", "Models/OnStreamCloseX86_64Contract", "Models/PBHead",
     "Models/PeerEvictARM64", "Models/PeerEvictX86_64", "Models/QConnOfARM64", "Models/QConnOfX86_64",
     "Models/QFinNotifyRISCV64", "Models/QFinRISCV64", "Models/QStreamBindRISCV64Schedule",
     "Models/QStreamOfRISCV64Schedule", "Models/StreamAbortARM64", "Models/StreamAbortRISCV64",
     "Models/StreamAbortX86_64", "Models/StreamFreeARM64", "Models/StreamFreeRISCV64",
     "Models/StreamNewRISCV64", "Models/StreamQueueRISCV64", "Models/StreamResetRISCV64",
     "Models/TopicFindX86_64Contract", "Proofs/HandleARM64", "Proofs/MplexHeaderX86_64Concurrency",
     "Proofs/SlotRISCV64", "Proofs/SlotX86_64Equal", "Proofs/StreamRISCV64Registers",
     "Reference/PBVarint", "Reference/QOpened", "Reference/SeenDropTail", "Reference/StreamMsOut",
     "Reference/StreamMsProto", "Requirements/AllocSlotARM64Equal",
     "Requirements/AllocSlotRISCV64Equal", "Requirements/AllocSlotX86_64Equal",
     "Requirements/ConnHandleARM64", "Requirements/ConnHandleX86_64",
     "Requirements/GsProposalARM64Equal", "Requirements/GsProposalRISCV64", "Requirements/IdxDel",
     "Requirements/MsProtoPutARM64Equal", "Requirements/MsPutARM64Equal",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/QConnOfRISCV64", "Requirements/QFinNotify", "Requirements/QResetARM64",
     "Requirements/QResetX86_64", "Requirements/QStreamBindARM64Equal",
     "Requirements/QStreamBindX86_64Equal", "Requirements/StreamARM64", "Requirements/StreamAbort",
     "Requirements/StreamFree", "Requirements/StreamQueue", "Requirements/StreamRISCV64Equal",
     "Requirements/StreamX86_64Equal",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Models/QConnOfRISCV64Schedule", "Models/QOpenedRISCV64",
     "Models/SeenDropTailRISCV64", "Models/StreamMsOutRISCV64", "Models/StreamMsProtoRISCV64",
     "Models/StreamNewRISCV64Contract", "Models/TopicGetScanX86_64", "Proofs/ConnHandleARM64Steps",
     "Proofs/ConnHandleX86_64Steps", "Proofs/HandleARM64Concurrency", "Proofs/SlotRISCV64Equal",
     "Proofs/StreamARM64Prefix", "Proofs/StreamRISCV64Boundary", "Reference/PBHead",
     "Reference/StreamPropose", "Requirements/GsProposalRISCV64Equal",
     "Requirements/IdxFindARM64Equal", "Requirements/IdxFindX86_64Equal",
     "Requirements/MsProtoPutRISCV64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/QConnOfARM64",
     "Requirements/QConnOfX86_64", "Requirements/QFin", "Requirements/QOpened",
     "Requirements/QResetARM64Equal", "Requirements/QResetX86_64Equal",
     "Requirements/QStreamBindRISCV64Equal", "Requirements/SeenDropTail",
     "Requirements/StreamARM64Equal", "Requirements/StreamMsOut", "Requirements/StreamMsProto",),
    ("Models/GSAllocARM64", "Models/GSAllocX86_64", "Models/HeapAllocARM64", "Models/HeapAllocX86_64",
     "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/QOpenedARM64",
     "Models/QOpenedX86_64", "Models/StreamMsOutARM64", "Models/StreamMsProtoARM64",
     "Models/StreamProposeARM64", "Models/StreamProposeRISCV64", "Models/StreamQueueARM64",
     "Models/StreamQueueX86_64", "Models/StreamResetARM64", "Models/StreamResetX86_64",
     "Models/TopicGetScanX86_64Contract", "Proofs/HandleARM64Equal", "Proofs/StreamARM64Setup",
     "Proofs/StreamRISCV64Memory", "Proofs/StreamX86_64Steps", "Reference/GSRpc", "Reference/PBBytes",
     "Reference/StreamOpen", "Requirements/HeapFreeX86_64Equal", "Requirements/PeerEvictARM64Equal",
     "Requirements/QConnOfARM64Equal", "Requirements/QConnOfRISCV64Equal",
     "Requirements/QConnOfX86_64Equal", "Requirements/StreamNewRISCV64Equal",
     "Requirements/StreamPropose",),
    ("Models/GSAllocRISCV64Contract", "Models/GSPushRISCV64Contract", "Models/GSRpcRISCV64",
     "Models/IdxDelRISCV64Contract", "Models/PBBytesARM64", "Models/PBBytesX86_64",
     "Models/QFinNotifyRISCV64Contract", "Models/StreamOpenARM64", "Models/StreamOpenRISCV64",
     "Models/StreamResetARM64Contract", "Models/StreamResetRISCV64Contract",
     "Models/StreamResetX86_64Contract", "Proofs/StreamARM64Call", "Proofs/StreamRISCV64Locality",
     "Proofs/StreamX86_64Memory", "Reference/GSSendExt", "Reference/GSSendSub", "Requirements/GSRpc",
     "Requirements/HeapFreeARM64Equal", "Requirements/HeapFreeRISCV64Equal", "Requirements/PBBytes",
     "Requirements/StreamOpen",),
    ("Models/GSAllocARM64Contract", "Models/GSAllocX86_64Contract", "Models/GSRpcRISCV64Contract",
     "Models/GSSendExtRISCV64", "Models/GSSendSubRISCV64", "Models/HeapAllocARM64Contract",
     "Models/HeapAllocX86_64Contract", "Models/IdxDelARM64Contract", "Models/IdxDelRISCV64Schedule",
     "Models/IdxDelX86_64Contract", "Models/PBBytesARM64Contract", "Models/PBBytesX86_64Contract",
     "Models/QFinRISCV64Contract", "Proofs/StreamARM64Return", "Proofs/StreamRISCV64Setup",
     "Proofs/StreamX86_64Setup", "Reference/GossipOutReady", "Requirements/GSAllocRISCV64Equal",
     "Requirements/GSPushRISCV64Equal", "Requirements/GSSendExt", "Requirements/GSSendSub",
     "Requirements/StreamResetARM64Equal", "Requirements/StreamResetRISCV64Equal",
     "Requirements/StreamResetX86_64Equal",),
    ("Models/GSSendExtRISCV64Contract", "Models/GSSendSubRISCV64Contract",
     "Models/GossipOutReadyRISCV64", "Models/IdxDelARM64Schedule", "Models/IdxDelX86_64Schedule",
     "Models/SeenDropTailRISCV64Contract", "Models/StreamAbortARM64Contract",
     "Models/StreamAbortRISCV64Contract", "Models/StreamAbortX86_64Contract",
     "Models/StreamFreeRISCV64Contract", "Models/StreamQueueRISCV64Contract",
     "Proofs/StreamARM64Concurrency", "Proofs/StreamRISCV64Call", "Proofs/StreamX86_64Call",
     "Requirements/GSAllocARM64Equal", "Requirements/GSAllocX86_64Equal",
     "Requirements/GSRpcRISCV64Equal", "Requirements/GossipOutReady",
     "Requirements/HeapAllocARM64Equal", "Requirements/HeapAllocX86_64Equal",
     "Requirements/IdxDelRISCV64Equal", "Requirements/PBBytesARM64Equal",
     "Requirements/PBBytesX86_64Equal",),
    ("Models/StreamFreeARM64Segments", "Models/StreamNewARM64Contract",
     "Models/StreamNewX86_64Contract", "Models/StreamQueueARM64Contract",
     "Models/StreamQueueRISCV64Schedule", "Models/StreamQueueX86_64Contract",
     "Proofs/StreamARM64Properties", "Proofs/StreamRISCV64Execution", "Proofs/StreamX86_64Execution",
     "Requirements/GSSendExtRISCV64Equal", "Requirements/GSSendSubRISCV64Equal",
     "Requirements/IdxDelARM64Equal", "Requirements/IdxDelX86_64Equal",
     "Requirements/SeenDropTailRISCV64Equal", "Requirements/StreamAbortARM64Equal",
     "Requirements/StreamAbortRISCV64Equal", "Requirements/StreamAbortX86_64Equal",
     "Requirements/StreamFreeRISCV64Equal",),
    ("Models/GossipOutReadyRISCV64Contract", "Models/QOpenedRISCV64Contract",
     "Models/StreamFreeARM64Contract", "Models/StreamQueueARM64Schedule",
     "Models/StreamQueueX86_64Schedule", "Proofs/StreamARM64Equal", "Proofs/StreamRISCV64Schedule",
     "Proofs/StreamX86_64Locality", "Requirements/StreamNewARM64Equal",
     "Requirements/StreamNewX86_64Equal", "Requirements/StreamQueueRISCV64Equal",),
    ("Models/QOpenedARM64Segments", "Models/QOpenedX86_64Segments",
     "Models/StreamMsOutRISCV64Contract", "Models/StreamMsProtoRISCV64Contract",
     "Proofs/StreamRISCV64Equal", "Proofs/StreamX86_64Schedule", "Requirements/QOpenedRISCV64Equal",
     "Requirements/StreamFreeARM64Equal", "Requirements/StreamQueueARM64Equal",
     "Requirements/StreamQueueX86_64Equal",),
    ("Models/QOpenedARM64Contract", "Models/QOpenedX86_64Contract", "Models/StreamMsOutARM64Contract",
     "Models/StreamMsOutRISCV64Schedule", "Models/StreamMsProtoARM64Contract",
     "Models/StreamMsProtoRISCV64Schedule", "Proofs/StreamX86_64Properties",),
    ("Models/StreamMsOutARM64Schedule", "Models/StreamMsProtoARM64Schedule",
     "Proofs/StreamX86_64Effects", "Requirements/QOpenedARM64Equal",
     "Requirements/QOpenedX86_64Equal", "Requirements/StreamMsOutRISCV64Equal",
     "Requirements/StreamMsProtoRISCV64Equal",),
    ("Models/StreamProposeRISCV64Contract", "Proofs/StreamX86_64Equal",
     "Requirements/StreamMsOutARM64Equal", "Requirements/StreamMsProtoARM64Equal",),
    ("Models/StreamProposeARM64Contract", "Models/StreamProposeRISCV64Schedule",),
    ("Models/StreamProposeARM64Schedule", "Requirements/StreamProposeRISCV64Equal",),
    ("Models/StreamOpenRISCV64Contract", "Requirements/StreamProposeARM64Equal",),
    ("Models/StreamOpenARM64Segments", "Requirements/StreamOpenRISCV64Equal",),
    ("Models/StreamOpenARM64Contract",),
)
SUBMISSION = (
    ("QOpenedARM64Steps", "QOpenedRISCV64Decode", "QOpenedWords", "QOpenedX86_64Effects",),
    ("QOpenedARM64Segments", "QOpenedRISCV64Fetch", "QOpenedReadSlot", "QOpenedX86_64Step0",
     "QOpenedX86_64Step16", "QOpenedX86_64Step32", "QOpenedX86_64Step48", "QOpenedX86_64Step64",
     "QOpenedX86_64Step80",),
    ("QOpenedARM64Memory", "QOpenedRISCV64Boundary", "QOpenedX86_64Steps",),
    ("QOpenedARM64Ranges", "QOpenedRISCV64Memory", "QOpenedX86_64Segments",),
    ("QOpenedARM64Finish", "QOpenedARM64LookupMemory", "QOpenedARM64PathAccept",
     "QOpenedARM64PathBind", "QOpenedARM64PathCancel", "QOpenedARM64PathCancelled",
     "QOpenedARM64PathCheck", "QOpenedARM64PathCreate", "QOpenedARM64PathFind",
     "QOpenedARM64PathFound", "QOpenedARM64PathInspect", "QOpenedARM64PathKind",
     "QOpenedARM64PathMade", "QOpenedARM64PathMatchConn", "QOpenedARM64PathReject",
     "QOpenedARM64PathRejected", "QOpenedARM64PathResolve", "QOpenedARM64PathTransport",
     "QOpenedARM64PathUnwanted", "QOpenedARM64PathWaiting", "QOpenedARM64PathWire",
     "QOpenedARM64Stable", "QOpenedARM64Start", "QOpenedRISCV64Ops", "QOpenedX86_64Memory",),
    ("QOpenedARM64CallBind", "QOpenedARM64CallReject", "QOpenedARM64LookupAgreement",
     "QOpenedARM64Resolve", "QOpenedRISCV64Recorded", "QOpenedX86_64Ranges",),
    ("QOpenedARM64CallCancel", "QOpenedARM64Create", "QOpenedARM64Search", "QOpenedRISCV64Delta",
     "QOpenedX86_64Finish", "QOpenedX86_64LookupMemory", "QOpenedX86_64PathAccept",
     "QOpenedX86_64PathBind", "QOpenedX86_64PathCancel", "QOpenedX86_64PathCancelled",
     "QOpenedX86_64PathCheck", "QOpenedX86_64PathCreate", "QOpenedX86_64PathFind",
     "QOpenedX86_64PathFound", "QOpenedX86_64PathInspect", "QOpenedX86_64PathKind",
     "QOpenedX86_64PathMade", "QOpenedX86_64PathMatchConn", "QOpenedX86_64PathReject",
     "QOpenedX86_64PathRejected", "QOpenedX86_64PathResolve", "QOpenedX86_64PathTransport",
     "QOpenedX86_64PathUnwanted", "QOpenedX86_64PathWaiting", "QOpenedX86_64PathWire",
     "QOpenedX86_64Start",),
    ("QOpenedARM64Later", "QOpenedRISCV64Frame", "QOpenedX86_64CallBind", "QOpenedX86_64CallReject",
     "QOpenedX86_64LookupAgreement", "QOpenedX86_64Resolve",),
    ("QOpenedARM64Tail", "QOpenedRISCV64Control", "QOpenedRISCV64Stack", "QOpenedX86_64CallCancel",
     "QOpenedX86_64Create", "QOpenedX86_64Search",),
    ("QOpenedARM64Inbound", "QOpenedARM64Local", "QOpenedRISCV64Transfer", "QOpenedX86_64Later",),
    ("QOpenedARM64Verified", "QOpenedRISCV64Branch", "QOpenedX86_64Tail",),
    ("QOpenedARM64Bound", "QOpenedRISCV64Ranges", "QOpenedX86_64Inbound", "QOpenedX86_64Local",),
    ("QOpenedARM64Trace", "QOpenedRISCV64Finish", "QOpenedRISCV64PathAccept",
     "QOpenedRISCV64PathBind", "QOpenedRISCV64PathCancel", "QOpenedRISCV64PathCancelled",
     "QOpenedRISCV64PathCheck", "QOpenedRISCV64PathCreate", "QOpenedRISCV64PathFind",
     "QOpenedRISCV64PathFound", "QOpenedRISCV64PathInspect", "QOpenedRISCV64PathKind",
     "QOpenedRISCV64PathMade", "QOpenedRISCV64PathMatchConn", "QOpenedRISCV64PathReject",
     "QOpenedRISCV64PathRejected", "QOpenedRISCV64PathResolve", "QOpenedRISCV64PathSave",
     "QOpenedRISCV64PathTransport", "QOpenedRISCV64PathUnwanted", "QOpenedRISCV64PathWaiting",
     "QOpenedRISCV64PathWire", "QOpenedRISCV64Stages", "QOpenedX86_64Verified",),
    ("QOpenedARM64Equal", "QOpenedRISCV64BindCall", "QOpenedRISCV64CancelCall",
     "QOpenedRISCV64CreateCall", "QOpenedRISCV64LookupCall", "QOpenedRISCV64RejectCall",
     "QOpenedRISCV64ResolveCall", "QOpenedX86_64Bound",),
    ("QOpenedRISCV64Tail", "QOpenedX86_64Trace",),
    ("QOpenedRISCV64Inbound", "QOpenedRISCV64Local", "QOpenedX86_64Equal",),
    ("QOpenedRISCV64Verify",),
    ("QOpenedRISCV64Bound",),
    ("QOpenedRISCV64Safety",),
    ("QOpenedRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.QOpened" then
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
    if len(prior) != 8948:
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
        filename = f"QOpened{isa}Equal"
        prefix = f"Libp2p.QOpened.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="q-opened-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
