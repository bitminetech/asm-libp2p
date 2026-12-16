#!/usr/bin/env python3
"""Check the partial message scoring Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/on-partial-score")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "6af7ad07fd74780595a83502b56b314d526366e6"
PRIOR_CANDIDATE = "83e305211d7cac23de3cbcc91268612178580112"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyARM64Steps", "BehaviourPenaltyRISCV64Control", "BehaviourPenaltyRISCV64Decode",
     "BehaviourPenaltyRounding", "BehaviourPenaltyX86_64Steps", "DecayRounding", "GSAllocReference",
     "HeapAllocReference", "HeapFreeARM64Steps", "HeapFreeMetadata", "HeapFreeRISCV64Decode",
     "HeapFreeRISCV64Unique", "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps",
     "IdxAddReduction", "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings",
     "IdxFindReference", "IdxFindX86_64Steps", "KeepOutboundPlan", "KeepOutboundRISCV64Decode",
     "KeepOutboundReference", "ListOutboundRISCV64Decode", "ListOutboundRISCV64Interleavings",
     "MsPutX86_64Steps", "MuxRstRISCV64Decode", "OnStreamCloseRISCV64Decode",
     "OnStreamCloseRISCV64Interleavings", "OnStreamCloseReference", "OnStreamCloseX86_64Steps",
     "PeerConnsRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings", "QFinRISCV64Decode",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags",
     "ScoreDeliveryARM64Steps", "ScoreDeliveryRISCV64Decode", "ScoreDeliveryReference",
     "ScoreInvalidARM64Steps", "ScoreInvalidRISCV64Decode", "ScoreInvalidReference",
     "SeenTailRISCV64Decode", "ShellLayoutReference", "StreamResetARM64Steps",
     "StreamResetRISCV64Decode", "TopicFindRISCV64Decode", "TopicFindRISCV64Interleavings",
     "TopicFindReference", "TopicFindX86_64Steps",),
    ("BehaviourPenaltyARM64Execution", "BehaviourPenaltyRISCV64Fetch", "BehaviourPenaltyRISCV64Jam",
     "BehaviourPenaltyRISCV64Normalize", "BehaviourPenaltyRISCV64PublicTrace",
     "BehaviourPenaltyRISCV64SumNormalize", "BehaviourPenaltyUnits",
     "BehaviourPenaltyX86_64Execution", "DecayARM64Rounding", "DecayX86_64Rounding",
     "GSAllocX86_64Effects", "HeapAllocX86_64Effects", "HeapFreeARM64Segments", "HeapFreeFields",
     "HeapFreeRISCV64Fetch", "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxDelReference",
     "IdxDelX86_64Effects", "IdxFindBounds", "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps",
     "IdxFindX86_64Locality", "IdxFindX86_64Segments", "KeepOutboundCursor",
     "KeepOutboundRISCV64Fetch", "ListOutboundRISCV64Fetch", "MuxRstRISCV64Fetch",
     "OnStreamCloseRISCV64Fetch", "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments",
     "PeerConnsRISCV64Steps", "PeerEvictARM64Segments", "PeerEvictX86_64Segments",
     "QEventRISCV64Fetch", "QFinRISCV64Fetch", "QStreamOfRISCV64Fetch", "ScoreDeliveryRISCV64Fetch",
     "ScoreDeliveryRISCV64Unique", "ScoreDeliveryX86_64Steps", "ScoreInvalidRISCV64Fetch",
     "ScoreInvalidRISCV64Unique", "ScoreInvalidX86_64Steps", "SeenFindReference",
     "SeenTailRISCV64Fetch", "ShellLayoutARM64Steps", "StreamQueueX86_64Effects",
     "StreamResetARM64Segments", "StreamResetRISCV64Fetch", "StreamResetRISCV64Unique",
     "TopicFindBounds", "TopicFindRISCV64Fetch", "TopicFindRISCV64Steps", "TopicFindX86_64Locality",
     "TopicFindX86_64Segments",),
    ("BehaviourPenaltyARM64Concurrency", "BehaviourPenaltyARM64Conversion",
     "BehaviourPenaltyARM64Dyadic", "BehaviourPenaltyRISCV64AlignmentMath",
     "BehaviourPenaltyRISCV64CountRound", "BehaviourPenaltyRISCV64Finish",
     "BehaviourPenaltyRISCV64Retire", "BehaviourPenaltyX86_64Concurrency", "DecayX86_64Encoding",
     "GSAllocX86_64Part0", "GSAllocX86_64Part1", "GSAllocX86_64Part2", "HeapAllocX86_64Part0",
     "HeapAllocX86_64Part1", "HeapAllocX86_64Part2", "HeapFreeWords", "IdLessRISCV64Boundary",
     "IdxDelBounds", "IdxDelX86_64Part0", "IdxDelX86_64Part1", "IdxDelX86_64Part2", "IdxFindAccess",
     "IdxFindRISCV64RAM", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "KeepOutboundWalk",
     "ListOutboundRISCV64Boundary", "ListOutboundRISCV64Steps", "MuxRstRISCV64Boundary",
     "MuxRstRISCV64Steps", "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM",
     "OnStreamCloseX86_64Ready", "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps",
     "QEventRISCV64Boundary", "QEventRISCV64Steps", "QStreamOfRISCV64Boundary",
     "QStreamOfRISCV64Steps", "ScoreDeliveryX86_64Segments", "ScoreInvalidRISCV64Deterministic",
     "ScoreInvalidX86_64Segments", "SeenTailRISCV64Steps", "StreamQueueX86_64Steps",
     "TopicFindARM64Steps", "TopicFindAccess", "TopicFindRISCV64RAM", "TopicFindX86_64Loop",
     "TopicFindX86_64Schedule",),
    ("BehaviourPenaltyARM64AddAlignment", "BehaviourPenaltyARM64Sticky",
     "BehaviourPenaltyRISCV64CountPath", "BehaviourPenaltyRISCV64RoundLeaf",
     "BehaviourPenaltyRISCV64Scalar", "BehaviourPenaltyX86_64Conversion", "GSAllocWords",
     "GSAllocX86_64Steps", "HeapAllocWords", "HeapAllocX86_64Steps", "HeapFreeRISCV64Boundary",
     "IdLessRISCV64Support", "IdxDelX86_64Length", "IdxDelX86_64Steps", "IdxFindRISCV64Boundary",
     "IdxFindX86_64Bytes", "KeepOutboundSearch", "ListOutboundRISCV64", "OnStreamCloseARM64Frame",
     "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QFinRISCV64Boundary", "QStreamOfRISCV64Support",
     "ScoreInvalidRISCV64Boundary", "SeenFindTransport", "StreamQueueX86_64Segments",
     "StreamResetFields", "StreamResetRISCV64Boundary", "TopicFindARM64Frame",
     "TopicFindARM64Schedule", "TopicFindRISCV64Boundary", "TopicFindX86_64Bytes",),
    ("BehaviourPenaltyARM64Far", "BehaviourPenaltyRISCV64AlignWord",
     "BehaviourPenaltyRISCV64Arithmetic", "BehaviourPenaltyRISCV64Boundary",
     "BehaviourPenaltyRISCV64Registers", "BehaviourPenaltyX86_64AddRound",
     "BehaviourPenaltyX86_64CountState", "GSAllocX86_64Segments", "HeapAllocX86_64Segments",
     "IdxDelX86_64Segments", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse", "KeepOutboundLoops",
     "KeepOutboundRISCV64Boundary", "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality",
     "PeerReleaseARM64Loop", "StreamQueueReference", "StreamResetView", "TopicFindARM64Loop",
     "TopicFindRISCV64Locality", "TopicFindX86_64Traverse",),
    ("BehaviourPenaltyARM64Add", "BehaviourPenaltyRISCV64AlignPath", "BehaviourPenaltyRISCV64Refine",
     "BehaviourPenaltyRISCV64RoundedPath", "BehaviourPenaltyX86_64AddAlign", "IdxFindRISCV64Path",
     "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "KeepOutboundSimulation",
     "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call", "ScoreDeliveryARM64Segments",
     "ScoreInvalidARM64Segments", "StreamResetTrailer", "TopicFindARM64Bytes", "TopicFindRISCV64Path",
     "TopicFindX86_64Call",),
    ("BehaviourPenaltyARM64Equal", "BehaviourPenaltyRISCV64Fields",
     "BehaviourPenaltyRISCV64FinitePath", "BehaviourPenaltyRISCV64Schedule",
     "BehaviourPenaltyRISCV64Sort", "BehaviourPenaltyX86_64Add", "IdxFindRISCV64Observations",
     "IdxFindRISCV64Scalar", "IdxFindX86_64Equal", "KeepOutboundRISCV64Steps",
     "OnStreamCloseRISCV64Observations", "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal",
     "ScoreDeliveryARM64Number", "TopicFindARM64Traverse", "TopicFindRISCV64Observations",
     "TopicFindRISCV64Scalar", "TopicFindX86_64Equal",),
    ("BehaviourPenaltyRISCV64Entry", "BehaviourPenaltyRISCV64FiniteReference",
     "BehaviourPenaltyRISCV64Invariants", "BehaviourPenaltyX86_64Numeric", "IdxFindRISCV64Ops",
     "KeepOutboundRISCV64Access", "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory",
     "PeerEvictX86_64Memory", "ScoreDeliveryARM64Min", "ScoreDeliveryX86_64Number",
     "TopicFindARM64Call", "TopicFindRISCV64Ops",),
    ("BehaviourPenaltyRISCV64Loads", "BehaviourPenaltyRISCV64Numeric", "BehaviourPenaltyRISCV64Tail",
     "BehaviourPenaltyX86_64Equal", "HeapFreeARM64Memory", "HeapFreeRISCV64Memory",
     "IdxDelX86_64Memory", "KeepOutboundRISCV64Memory", "OnStreamCloseRISCV64Return",
     "PeerEvictX86_64Setup", "QFinRISCV64Ops", "ScoreDeliveryARM64Absent",
     "ScoreDeliveryARM64Disabled", "ScoreDeliveryARM64Empty", "ScoreDeliveryARM64Found",
     "ScoreDeliveryRISCV64Deterministic", "ScoreDeliveryX86_64Absent", "ScoreDeliveryX86_64Disabled",
     "ScoreDeliveryX86_64Empty", "ScoreDeliveryX86_64Found", "ScoreDeliveryX86_64Min",
     "ScoreInvalidARM64Absent", "ScoreInvalidARM64Disabled", "ScoreInvalidARM64Empty",
     "ScoreInvalidARM64Found", "ScoreInvalidRISCV64Ops", "ScoreInvalidX86_64Absent",
     "ScoreInvalidX86_64Disabled", "ScoreInvalidX86_64Empty", "ScoreInvalidX86_64Found",
     "ScoreRejectedRISCV64CounterTail", "StreamResetRISCV64Memory", "TopicFindARM64Equal",
     "TopicFindRISCV64Store",),
    ("BehaviourPenaltyRISCV64Middle", "GSAllocX86_64Memory", "HeapAllocX86_64Memory",
     "HeapFreeARM64ABI", "HeapFreeARM64Entry", "HeapFreeARM64Flags", "HeapFreeARM64Probe",
     "HeapFreeARM64Top", "HeapFreeRISCV64Ops", "IdxDelX86_64Frame", "KeepOutboundRISCV64BranchOps",
     "KeepOutboundRISCV64Move", "KeepOutboundRISCV64Spill", "OnStreamCloseRISCV64Ops",
     "ScoreDeliveryARM64Memory", "ScoreDeliveryX86_64Memory", "ScoreInvalidARM64Equal",
     "ScoreInvalidRISCV64Recorded", "ScoreInvalidX86_64Equal", "StreamResetRISCV64Ops",
     "TopicFindRISCV64Return",),
    ("BehaviourPenaltyRISCV64Call", "GSAllocX86_64Back", "GSAllocX86_64Safe", "HeapFreeARM64Detach00",
     "HeapFreeARM64Detach01", "HeapFreeARM64Detach10", "HeapFreeARM64Detach11",
     "HeapFreeARM64Insert0", "HeapFreeARM64Insert1", "HeapFreeARM64Setup", "HeapFreeRISCV64Recorded",
     "IdxDelX86_64Init", "IdxDelX86_64Rounds", "KeepOutboundRISCV64Saved", "ScoreDeliveryARM64First",
     "ScoreDeliveryX86_64Entry", "ScoreDeliveryX86_64FirstEq", "ScoreDeliveryX86_64FirstGt",
     "ScoreDeliveryX86_64FirstLt", "ScoreDeliveryX86_64FirstUnord", "ScoreDeliveryX86_64MeshEq",
     "ScoreDeliveryX86_64MeshGt", "ScoreDeliveryX86_64MeshLt", "ScoreDeliveryX86_64MeshUnord",
     "ScoreInvalidRISCV64Branch", "ScoreRejectedRISCV64CounterCall", "StreamResetRISCV64Recorded",
     "TopicFindRISCV64Setup",),
    ("BehaviourPenaltyRISCV64Equal", "GSAllocX86_64Advance", "GSAllocX86_64Exhausted",
     "GSAllocX86_64Finish", "GSAllocX86_64Grow", "GSAllocX86_64Init", "GSAllocX86_64Ready",
     "GSAllocX86_64Split", "GSAllocX86_64Start", "GSAllocX86_64Take", "GSAllocX86_64TakeNext",
     "GSAllocX86_64Toolarge", "HeapFreeARM64Walk", "HeapFreeRISCV64Branch", "HeapFreeRISCV64Scalar",
     "IdxDelX86_64Bytes", "KeepOutboundRISCV64Data", "ScoreDeliveryARM64Mesh",
     "ScoreDeliveryX86_64FirstBlock", "ScoreDeliveryX86_64MeshBlock", "StreamResetRISCV64Branch",
     "TopicFindRISCV64Iteration",),
    ("GSAllocX86_64Equal", "HeapFreeARM64Equal", "HeapFreeRISCV64Loop", "IdxDelX86_64Hash",
     "KeepOutboundRISCV64Restore", "ScoreDeliveryARM64Equal", "ScoreDeliveryX86_64Finish",
     "TopicFindRISCV64Loop",),
    ("HeapFreeRISCV64Begin0", "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0",
     "HeapFreeRISCV64Choose1", "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01",
     "HeapFreeRISCV64Detach10", "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0",
     "HeapFreeRISCV64Insert1", "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1",
     "HeapFreeRISCV64Promote", "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1",
     "IdxDelX86_64Start", "KeepOutboundRISCV64Return", "ScoreDeliveryX86_64Equal",
     "StreamResetARM64Memory", "TopicFindRISCV64Call",),
    ("HeapFreeRISCV64Walk", "IdxDelX86_64Probe", "KeepOutboundRISCV64Control",
     "StreamResetARM64Setup", "TopicFindRISCV64Equal",),
    ("HeapFreeRISCV64Finish", "IdxDelX86_64Occupied", "KeepOutboundRISCV64Branch",),
    ("HeapFreeRISCV64Safety", "IdxDelX86_64Finish", "IdxDelX86_64Jumps",
     "KeepOutboundRISCV64LoopState",),
    ("HeapFreeRISCV64Equal", "IdxDelX86_64Advance", "KeepOutboundRISCV64CellOps",),
    ("IdxDelX86_64Move", "ScoreInvalidRISCV64Finish", "StreamResetRISCV64Frame",),
    ("IdxDelX86_64Sides", "ScoreInvalidRISCV64Absent", "ScoreInvalidRISCV64Disabled",
     "ScoreInvalidRISCV64Empty", "ScoreInvalidRISCV64Found", "StreamResetRISCV64Setup",),
    ("IdxDelX86_64Choose", "ScoreInvalidRISCV64Safe", "ScoreRejectedRISCV64CounterAbsent",
     "ScoreRejectedRISCV64CounterDisabled", "ScoreRejectedRISCV64CounterEmpty",
     "StreamResetRISCV64Transfer",),
    ("IdxDelX86_64Traverse", "ScoreInvalidRISCV64Equal", "StreamResetRISCV64Test",),
    ("IdxDelX86_64Verify", "ScoreRejectedRISCV64CounterSkip", "StreamResetRISCV64Enter",
     "StreamResetRISCV64Finish",),
    ("IdxDelX86_64Equal", "ScoreRejectedRISCV64Counter", "StreamResetRISCV64Nested",
     "StreamResetRISCV64Trailer",),
    ("ScoreDeliveryRISCV64Boundary", "StreamQueueX86_64Memory", "StreamResetRISCV64Call",
     "StreamResetRISCV64Exit",),
    ("ScoreDeliveryRISCV64Memory", "StreamResetRISCV64Equal",),
    ("ScoreDeliveryRISCV64Ops",),
    ("ScoreDeliveryRISCV64Recorded",),
    ("ScoreDeliveryRISCV64Branch", "ScoreDeliveryRISCV64Frame",),
    ("ScoreDeliveryRISCV64Delta", "ScoreDeliveryRISCV64Finish", "ScoreDeliveryRISCV64Transfer",),
    ("ScoreDeliveryRISCV64Absent", "ScoreDeliveryRISCV64Disabled", "ScoreDeliveryRISCV64Empty",
     "ScoreDeliveryRISCV64Found", "ScoreDeliveryRISCV64Slots",),
    ("ScoreDeliveryRISCV64Control",),
    ("ScoreDeliveryRISCV64Number", "ScoreDeliveryRISCV64Start",),
    ("ScoreDeliveryRISCV64Child", "ScoreDeliveryRISCV64Scalar",),
    ("ScoreDeliveryRISCV64Reload",),
    ("ScoreDeliveryRISCV64CSR", "ScoreDeliveryRISCV64Ordered",),
    ("ScoreDeliveryRISCV64Nan",),
    ("ScoreDeliveryRISCV64Min",),
    ("ScoreDeliveryRISCV64Count",),
    ("ScoreDeliveryRISCV64Mesh",),
    ("ScoreDeliveryRISCV64Restore",),
    ("ScoreDeliveryRISCV64Safety",),
    ("ScoreDeliveryRISCV64Equal",),
)
EXPECTED = (
    ("Models/BehaviourPenaltyARM64", "Models/BehaviourPenaltyX86_64", "Models/HandleX86_64",
     "Models/IdxFindRISCV64", "Models/MplexHeaderX86_64", "Models/MsPutRISCV64",
     "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64",
     "Models/PeerReleaseRISCV64", "Models/QStreamOfRISCV64", "Models/RISCV64FFlags",
     "Models/SeenTailRISCV64", "Models/TopicFindRISCV64", "Models/TopicTidyRISCV64",
     "Models/VarintPutARM64", "Reference/AppStream", "Reference/BehaviourPenalty", "Reference/Decay",
     "Reference/Hash", "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd",
     "Reference/KeepOutbound", "Reference/McArgs", "Reference/MplexHeader", "Reference/MsPut",
     "Reference/MuxRst", "Reference/Peer", "Reference/PeerRelease", "Reference/PeerTopicAt",
     "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellEvent", "Reference/ShellLayout",
     "Reference/TopicAt", "Reference/TopicTidy",),
    ("Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/MplexHeaderARM64",
     "Models/MsPutX86_64", "Models/MuxRstRISCV64RAM", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Proofs/HandleX86_64Steps", "Proofs/TopicTidyRISCV64Decode",
     "Reference/GSAlloc", "Reference/HeapAlloc", "Reference/IdxFind", "Reference/OnStreamClose",
     "Reference/Params", "Reference/PeerEvict", "Reference/QStreamOf", "Reference/SeenTail",
     "Reference/StreamRemoteFin", "Reference/StreamReset", "Reference/TopicFind",
     "Requirements/BehaviourPenaltyARM64", "Requirements/BehaviourPenaltyX86_64",
     "Requirements/HeapFree", "Requirements/IdLessRISCV64",),
    ("Models/BehaviourPenaltyRISCV64Scalar", "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule",
     "Models/IdxAddARM64Contract", "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64",
     "Models/MsPutRISCV64Contract", "Models/OnStreamCloseARM64",
     "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64", "Models/PBVarint",
     "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/TopicFindARM64", "Models/TopicFindRISCV64Contract",
     "Models/TopicFindX86_64", "Proofs/TopicTidyRISCV64Steps", "Reference/IdxDel", "Reference/QFin",
     "Reference/ScoreDelivery", "Reference/ScoreInvalid", "Reference/SeenFind",
     "Reference/StreamQueue", "Requirements/BehaviourPenaltyARM64Equal",
     "Requirements/BehaviourPenaltyX86_64Equal", "Requirements/GSAlloc", "Requirements/HeapAlloc",
     "Requirements/KeepOutboundRISCV64", "Requirements/MuxRstRISCV64",
     "Requirements/QStreamOfRISCV64", "Requirements/StreamRemoteFin", "Requirements/StreamReset",),
    ("Models/HeapFreeRISCV64", "Models/HeapFreeX86_64", "Models/IdxDelX86_64",
     "Models/IdxFindRISCV64Schedule", "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/QFinNotifyRISCV64", "Models/QFinRISCV64",
     "Models/QStreamOfRISCV64Schedule", "Models/ScoreDeliveryRISCV64", "Models/ScoreInvalidRISCV64",
     "Models/StreamResetRISCV64", "Models/TopicFindARM64Contract", "Models/TopicFindRISCV64Schedule",
     "Models/TopicFindX86_64Contract", "Reference/OnPartialScore", "Reference/PBVarint",
     "Reference/ScoreValid", "Requirements/BehaviourPenaltyRISCV64", "Requirements/IdxDel",
     "Requirements/KeepOutboundRISCV64Access", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal", "Requirements/QFinNotify", "Requirements/ScoreDelivery",
     "Requirements/ScoreInvalid", "Requirements/StreamQueue",),
    ("Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/OnPartialScoreARM64", "Models/OnPartialScoreRISCV64",
     "Models/OnPartialScoreX86_64", "Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/TopicGetScanX86_64", "Reference/PBHead", "Requirements/BehaviourPenaltyRISCV64Execution",
     "Requirements/IdxFindX86_64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnPartialScore", "Requirements/OnStreamCloseARM64Equal",
     "Requirements/OnStreamCloseRISCV64Equal", "Requirements/OnStreamCloseX86_64Equal",
     "Requirements/QFin", "Requirements/TopicFindARM64Equal", "Requirements/TopicFindRISCV64Equal",
     "Requirements/TopicFindX86_64Equal",),
    ("Models/GSAllocX86_64", "Models/HeapAllocARM64", "Models/HeapAllocX86_64",
     "Models/HeapFreeARM64Path", "Models/HeapFreeRISCV64Path", "Models/ScoreDeliveryARM64",
     "Models/ScoreDeliveryX86_64", "Models/ScoreInvalidARM64", "Models/ScoreInvalidX86_64",
     "Models/StreamQueueX86_64", "Models/StreamResetARM64", "Models/StreamResetX86_64",
     "Models/TopicGetScanX86_64Contract", "Reference/PBBytes",
     "Requirements/BehaviourPenaltyRISCV64Equal", "Requirements/HeapFreeX86_64Equal",),
    ("Models/PBBytesX86_64", "Models/QFinNotifyRISCV64Contract", "Models/ScoreInvalidRISCV64Contract",
     "Models/StreamResetARM64Contract", "Models/StreamResetRISCV64Contract",
     "Models/StreamResetX86_64Contract", "Requirements/HeapFreeARM64Equal",
     "Requirements/HeapFreeRISCV64Equal", "Requirements/PBBytes",),
    ("Models/GSAllocX86_64Contract", "Models/HeapAllocARM64Contract",
     "Models/HeapAllocX86_64Contract", "Models/IdxDelX86_64Contract", "Models/PBBytesX86_64Contract",
     "Models/QFinRISCV64Contract", "Models/ScoreDeliveryARM64Contract",
     "Models/ScoreDeliveryX86_64Contract", "Models/ScoreInvalidARM64Contract",
     "Models/ScoreInvalidX86_64Contract", "Requirements/ScoreInvalidRISCV64Equal",
     "Requirements/StreamResetRISCV64Equal",),
    ("Models/IdxDelX86_64Schedule", "Models/ScoreDeliveryRISCV64Contract",
     "Requirements/GSAllocX86_64Equal", "Requirements/HeapAllocARM64Equal",
     "Requirements/HeapAllocX86_64Equal", "Requirements/PBBytesX86_64Equal",
     "Requirements/ScoreDeliveryARM64Equal", "Requirements/ScoreDeliveryX86_64Equal",
     "Requirements/ScoreInvalidARM64Equal", "Requirements/ScoreInvalidX86_64Equal",),
    ("Models/OnPartialScoreARM64Segments", "Models/OnPartialScoreX86_64Segments",
     "Models/ScoreDeliveryRISCV64Path", "Models/StreamQueueX86_64Contract",
     "Requirements/IdxDelX86_64Equal",),
    ("Models/OnPartialScoreARM64Contract", "Models/OnPartialScoreX86_64Contract",
     "Models/StreamQueueX86_64Schedule", "Requirements/ScoreDeliveryRISCV64Equal",),
    ("Models/OnPartialScoreRISCV64Contract", "Requirements/OnPartialScoreARM64Equal",
     "Requirements/OnPartialScoreX86_64Equal", "Requirements/StreamQueueX86_64Equal",),
    ("Requirements/OnPartialScoreRISCV64Equal",),
)
SUBMISSION = (
    ("OnPartialScoreARM64Steps", "OnPartialScoreARM64Timing", "OnPartialScoreRISCV64Decode",
     "OnPartialScoreRISCV64Timing", "OnPartialScoreReference", "OnPartialScoreX86_64Steps",
     "OnPartialScoreX86_64Timing",),
    ("OnPartialScoreARM64Segments", "OnPartialScoreRISCV64Fetch", "OnPartialScoreX86_64Segments",),
    ("OnPartialScoreARM64Memory", "OnPartialScoreRISCV64Boundary", "OnPartialScoreX86_64Memory",),
    ("OnPartialScoreARM64Start", "OnPartialScoreARM64Writes", "OnPartialScoreRISCV64Memory",
     "OnPartialScoreX86_64Start", "OnPartialScoreX86_64Writes",),
    ("OnPartialScoreARM64Address", "OnPartialScoreARM64Calls", "OnPartialScoreARM64Inspect",
     "OnPartialScoreARM64Return", "OnPartialScoreRISCV64Ops", "OnPartialScoreX86_64Address",
     "OnPartialScoreX86_64Calls", "OnPartialScoreX86_64Inspect", "OnPartialScoreX86_64Return",),
    ("OnPartialScoreARM64Body", "OnPartialScoreARM64Callees", "OnPartialScoreARM64Find",
     "OnPartialScoreARM64Load", "OnPartialScoreRISCV64Recorded", "OnPartialScoreX86_64Body",
     "OnPartialScoreX86_64Callees", "OnPartialScoreX86_64Find",),
    ("OnPartialScoreARM64Check", "OnPartialScoreARM64Score", "OnPartialScoreRISCV64Delta",
     "OnPartialScoreX86_64Check", "OnPartialScoreX86_64Score",),
    ("OnPartialScoreARM64Select", "OnPartialScoreRISCV64Frame", "OnPartialScoreX86_64Select",),
    ("OnPartialScoreARM64Complete", "OnPartialScoreRISCV64Control", "OnPartialScoreRISCV64Stack",
     "OnPartialScoreX86_64Complete",),
    ("OnPartialScoreARM64Bound", "OnPartialScoreRISCV64Changes", "OnPartialScoreRISCV64Restore",
     "OnPartialScoreRISCV64Transfer", "OnPartialScoreX86_64Bound",),
    ("OnPartialScoreARM64Equal", "OnPartialScoreRISCV64Branch", "OnPartialScoreRISCV64Safety",
     "OnPartialScoreX86_64Equal",),
    ("OnPartialScoreRISCV64Ready",),
    ("OnPartialScoreRISCV64Start", "OnPartialScoreRISCV64Writes",),
    ("OnPartialScoreRISCV64Check", "OnPartialScoreRISCV64Delivery", "OnPartialScoreRISCV64Invalid",),
    ("OnPartialScoreRISCV64Lookup",),
    ("OnPartialScoreRISCV64Inspect", "OnPartialScoreRISCV64Prepare",),
    ("OnPartialScoreRISCV64Complete",),
    ("OnPartialScoreRISCV64Bound",),
    ("OnPartialScoreRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.OnPartialScore" then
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
    if len(prior) != 5492:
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
        filename = f"OnPartialScore{isa}Equal"
        prefix = f"Libp2p.OnPartialScore.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="on-partial-score-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
