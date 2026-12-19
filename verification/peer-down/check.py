#!/usr/bin/env python3
"""Check the peer disconnection Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/peer-down")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "8ca006ba76edb74db81d41a1ed1459b680398750"
PRIOR_CANDIDATE = "18e9271073acaa4bd410fc718ea22e90086e0421"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Control", "BehaviourPenaltyRISCV64Decode", "BehaviourPenaltyRounding",
     "BehaviourPenaltyX86_64Steps", "CandidatesReference", "DecayRISCV64Control",
     "DecayRISCV64Decode", "DecayRISCV64Expansion", "DecayRISCV64Numerics", "DecayRISCV64Shift",
     "DecayRounding", "GSAllocARM64Steps", "GSAllocReference", "GSPushARM64Steps", "GSPushFields",
     "GSRpcARM64Steps", "GSSendGraftARM64Steps", "GossipPeerDownARM64Steps", "GossipPeerDownLayout",
     "GossipPeerDownRISCV64Steps", "HeapFreeARM64Steps", "HeapFreeMetadata", "HeapFreeRISCV64Decode",
     "HeapFreeRISCV64Unique", "IdLessRISCV64Decode", "IdLessRISCV64Interleavings", "IdxAddARM64Steps",
     "IdxAddReduction", "IdxFindLayout", "IdxFindRISCV64Decode", "IdxFindRISCV64Interleavings",
     "IdxFindReference", "IdxFindX86_64Steps", "KeepOutboundPlan", "KeepOutboundRISCV64Decode",
     "KeepOutboundReference", "ListOutboundRISCV64Decode", "ListOutboundRISCV64Interleavings",
     "ListOutboundX86_64Steps", "MeshRemoveARM64Steps", "MeshRemoveRISCV64Steps", "MplexEmitBounds",
     "MplexEmitMemory", "MsPutX86_64Steps", "MuxRstRISCV64Decode", "MuxRstRISCV64Interleavings",
     "MuxRstRISCV64RAM", "OnStreamCloseRISCV64Decode", "OnStreamCloseRISCV64Interleavings",
     "OnStreamCloseReference", "OnStreamCloseX86_64Steps", "PeerConnsRISCV64Decode",
     "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps", "PeerOtherX86_64Steps",
     "PeerReleaseRISCV64Decode", "PeerReleaseRISCV64Interleavings", "PeerReleaseReference",
     "PeerReleaseX86_64Steps", "PromiseDropPeerRISCV64Decode", "PromiseDropPeerX86_64Memory",
     "PromiseDropPeerX86_64Unique", "QEventRISCV64Decode", "QEventRISCV64Interleavings",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "RISCV64FFlags", "RandomBelowNumber",
     "RandomBlockReference", "ScoreDeliveryARM64Steps", "ScoreDeliveryReference",
     "ScoreInvalidRISCV64Decode", "ScoreInvalidReference", "ScoreMeshLeaveARM64Steps",
     "ScoreMeshLeaveRISCV64Decode0", "ScoreMeshLeaveRISCV64Decode1", "ScoreMeshLeaveRISCV64Decode2",
     "ScoreMeshLeaveRISCV64Decode3", "ScoreMeshLeaveRISCV64Decode4", "ScoreMeshLeaveRISCV64Decode5",
     "ScoreMeshLeaveRISCV64Decode6", "ScoreMeshLeaveRISCV64Decode7", "ScoreMeshLeaveRISCV64Decode8",
     "ScoreMeshLeaveRISCV64Decode9", "SeenDeliveredARM64Steps", "ShellClockX86_64LinuxEffect",
     "ShellEventRISCV64Decode", "ShellEventRISCV64Interleavings", "ShellEventReference",
     "ShellEventX86_64Steps", "ShellLayoutReference", "ShuffleOrder",),
    ("BehaviourPenaltyRISCV64Fetch", "BehaviourPenaltyRISCV64Jam", "BehaviourPenaltyRISCV64Normalize",
     "BehaviourPenaltyRISCV64PublicTrace", "BehaviourPenaltyRISCV64SumNormalize",
     "BehaviourPenaltyUnits", "CandidatesAddresses", "CandidatesX86_64Effect",
     "ChunkTakeX86_64Effects", "DecayARM64Rounding", "DecayRISCV64Fetch", "DecayRISCV64Retire",
     "DecayRISCV64Tininess", "DecayX86_64Rounding", "GSAllocARM64Segments", "GSAllocX86_64Effects",
     "GSPushARM64Segments", "GSRpcARM64Segments", "GSSendGraftARM64Segments",
     "GossipPeerDownARM64Segments", "GossipPeerDownRISCV64Fetch", "GossipPeerDownView",
     "GossipPeerDownX86_64Effects", "HeapFreeARM64Segments", "HeapFreeFields", "HeapFreeRISCV64Fetch",
     "IdLessRISCV64Fetch", "IdxAddARM64Frame", "IdxDelReference", "IdxDelX86_64Effects",
     "IdxFindBounds", "IdxFindRISCV64Fetch", "IdxFindRISCV64Steps", "IdxFindX86_64Locality",
     "IdxFindX86_64Segments", "KeepOutboundCursor", "KeepOutboundRISCV64Fetch",
     "ListOutboundRISCV64Fetch", "ListOutboundX86_64", "McSentX86_64Steps", "MeshRemoveARM64Segments",
     "MeshRemoveRISCV64Fetch", "MeshRemoveX86_64Effects", "MplexEmitSchedule", "MplexEmitX86_64Agree",
     "MplexEmitX86_64Effects", "MuxRstRISCV64Fetch", "OnStreamCloseRISCV64Fetch",
     "OnStreamCloseRISCV64Steps", "OnStreamCloseX86_64Segments", "PeerConnsRISCV64Steps",
     "PeerEvictARM64Segments", "PeerEvictX86_64Segments", "PeerReleaseRISCV64Fetch",
     "PeerReleaseRISCV64Steps", "PeerReleaseX86_64Locality", "PeerReleaseX86_64Segments",
     "PromiseDropPeerARM64Steps", "PromiseDropPeerX86_64Steps", "QEventRISCV64Fetch",
     "QStreamOfRISCV64Fetch", "RandomBlockPack", "ScoreDeliveryX86_64Steps",
     "ScoreInvalidRISCV64Fetch", "ScoreInvalidRISCV64Unique", "ScoreMeshLeaveRISCV64Decode",
     "ScoreMeshLeaveX86_64Steps", "SeenFindReference", "ShellEventRISCV64Fetch",
     "ShellEventRISCV64Steps", "ShellEventX86_64Locality", "ShellEventX86_64Segments",
     "ShellLayoutARM64Steps", "StreamQueueX86_64Effects",),
    ("BehaviourPenaltyARM64Dyadic", "BehaviourPenaltyRISCV64AlignmentMath",
     "BehaviourPenaltyRISCV64CountRound", "BehaviourPenaltyRISCV64Finish",
     "BehaviourPenaltyRISCV64Retire", "CandidatesX86_64Block0", "CandidatesX86_64Block10",
     "CandidatesX86_64Block20", "CandidatesX86_64Block30", "CandidatesX86_64Block40",
     "CandidatesX86_64Block50", "CandidatesX86_64Block60", "CandidatesX86_64Block70",
     "CandidatesX86_64Block80", "ChunkTakeX86_64Steps", "DecayRISCV64Boundary", "DecayRISCV64Scalar",
     "DecayX86_64Encoding", "GSAllocX86_64Part0", "GSAllocX86_64Part1", "GSAllocX86_64Part2",
     "GossipPeerDownVisit", "GossipPeerDownX86_64Steps", "HeapFreeWords", "HeapFreeX86_64Effect",
     "IdLessRISCV64Boundary", "IdxDelBounds", "IdxDelX86_64Part0", "IdxDelX86_64Part1",
     "IdxDelX86_64Part2", "IdxFindAccess", "IdxFindRISCV64RAM", "IdxFindX86_64Loop",
     "IdxFindX86_64Schedule", "KeepOutboundWalk", "KeepOutboundX86_64Call",
     "ListOutboundRISCV64Boundary", "ListOutboundRISCV64Steps", "MeshRemoveX86_64Steps",
     "MplexEmitCompose", "MplexEmitReceipts", "MplexEmitX86_64Reserve", "MplexEmitX86_64Step0",
     "MplexEmitX86_64Step112", "MplexEmitX86_64Step128", "MplexEmitX86_64Step144",
     "MplexEmitX86_64Step16", "MplexEmitX86_64Step160", "MplexEmitX86_64Step32",
     "MplexEmitX86_64Step48", "MplexEmitX86_64Step64", "MplexEmitX86_64Step80",
     "MplexEmitX86_64Step96", "MuxRstRISCV64Boundary", "MuxRstRISCV64Steps",
     "OnStreamCloseARM64Steps", "OnStreamCloseRISCV64RAM", "OnStreamCloseX86_64Ready",
     "PeerConnsRISCV64RAM", "PeerReleaseARM64Steps", "PeerReleaseRISCV64RAM", "PeerReleaseX86_64Loop",
     "PeerReleaseX86_64Schedule", "PromiseDropPeerARM64Path", "PromiseDropPeerARM64Schedule",
     "PromiseDropPeerX86_64Locality", "PromiseDropPeerX86_64Path", "QEventRISCV64Boundary",
     "QEventRISCV64Steps", "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps",
     "RandomBlockARM64Call", "RandomBlockMaterial", "ScoreDeliveryX86_64Segments",
     "ScoreInvalidRISCV64Deterministic", "ScoreMeshLeaveRISCV64Fetch", "ScoreMeshLeaveX86_64Segments",
     "ShellEventARM64Steps", "ShellEventRISCV64RAM", "ShellEventX86_64Loop",
     "ShellEventX86_64Schedule", "StreamQueueX86_64Steps",),
    ("BehaviourPenaltyARM64AddAlignment", "BehaviourPenaltyARM64Sticky",
     "BehaviourPenaltyRISCV64CountPath", "BehaviourPenaltyRISCV64RoundLeaf",
     "BehaviourPenaltyRISCV64Scalar", "BehaviourPenaltyX86_64Conversion", "CandidatesX86_64Steps",
     "ChunkTakeX86_64Segments", "DecayRISCV64Fields", "DecayRISCV64Public", "DecayRISCV64Registers",
     "DecayRISCV64Segments", "DecayRISCV64Threshold", "GSAllocWords", "GSAllocX86_64Steps",
     "GossipPeerDownX86_64Segments", "HeapFreeRISCV64Boundary", "HeapFreeX86_64Steps0",
     "HeapFreeX86_64Steps1", "HeapFreeX86_64Steps2", "IdLessRISCV64Support", "IdxDelX86_64Length",
     "IdxDelX86_64Steps", "IdxFindRISCV64Boundary", "IdxFindX86_64Bytes", "KeepOutboundSearch",
     "ListOutboundRISCV64", "MeshRemoveX86_64Segments", "MplexEmitMove", "MplexEmitX86_64Group0",
     "MplexEmitX86_64Group112", "MplexEmitX86_64Group128", "MplexEmitX86_64Group144",
     "MplexEmitX86_64Group16", "MplexEmitX86_64Group160", "MplexEmitX86_64Group32",
     "MplexEmitX86_64Group48", "MplexEmitX86_64Group64", "MplexEmitX86_64Group80",
     "MplexEmitX86_64Group96", "MplexEmitX86_64Transfer", "MuxRstRISCV64Support",
     "OnStreamCloseARM64Frame", "OnStreamCloseRISCV64Boundary", "PeerReleaseARM64Frame",
     "PeerReleaseARM64Schedule", "PeerReleaseRISCV64Boundary", "PeerReleaseX86_64Call",
     "PromiseDropPeerARM64Execution", "PromiseDropPeerRISCV64Fetch", "PromiseDropPeerX86_64Schedule",
     "PromiseDropPeerX86_64Segments", "QEventRISCV64Support", "QStreamOfRISCV64Support",
     "RandomBlockGeometry", "ScoreInvalidRISCV64Boundary", "ScoreMeshLeaveRISCV64Round",
     "SeenFindTransport", "ShellEventARM64Frame", "ShellEventARM64Schedule",
     "ShellEventRISCV64Boundary", "ShellEventX86_64Call", "StreamQueueX86_64Segments",),
    ("BehaviourPenaltyARM64Far", "BehaviourPenaltyRISCV64AlignWord",
     "BehaviourPenaltyRISCV64Arithmetic", "BehaviourPenaltyRISCV64Boundary",
     "BehaviourPenaltyRISCV64Registers", "BehaviourPenaltyX86_64AddRound", "CandidatesX86_64Segments",
     "ChunkTakeFields", "DecayRISCV64Normalize", "DecayRISCV64Refine", "DecayRISCV64RoundBits",
     "DecayRISCV64Scan", "DecayRISCV64Special", "GSAllocX86_64Segments", "GSRpcWords",
     "HeapFreeX86_64Steps", "IdxDelX86_64Segments", "IdxFindRISCV64Locality", "IdxFindX86_64Traverse",
     "KeepOutboundLoops", "KeepOutboundRISCV64Boundary", "MplexEmitX86_64Steps",
     "OnStreamCloseARM64Ready", "OnStreamCloseRISCV64Locality", "PeerReleaseARM64Loop",
     "PeerReleaseRISCV64Locality", "PeerReleaseX86_64Equal", "PromiseDropPeerARM64Memory",
     "PromiseDropPeerRISCV64Boundary", "PromiseDropPeerRISCV64Commute", "PromiseDropPeerX86_64Loop",
     "RandomBlockARM64Grants", "RandomBlockBounds", "ShellEventARM64Loop",
     "ShellEventRISCV64Locality", "ShellEventX86_64Equal", "StreamQueueReference",),
    ("ActionReserveX86_64Equal", "BehaviourPenaltyARM64Add", "BehaviourPenaltyRISCV64AlignPath",
     "BehaviourPenaltyRISCV64Refine", "BehaviourPenaltyRISCV64RoundedPath",
     "BehaviourPenaltyX86_64AddAlign", "DecayRISCV64Finite", "DecayRISCV64Quantum",
     "DecayRISCV64Schedule", "GSRpcEdits", "GSRpcLimits", "HeapFreeX86_64Segments",
     "IdxFindRISCV64Path", "IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "KeepOutboundSimulation",
     "MplexEmitFits", "MplexEmitX86_64Segments", "OnStreamCloseRISCV64Path", "PeerReleaseARM64Call",
     "PeerReleaseRISCV64Path", "PromiseDropPeerARM64Equal", "PromiseDropPeerRISCV64Locality",
     "PromiseDropPeerRISCV64Unique", "PromiseDropPeerX86_64Equal", "RandomBelowARM64Fetch",
     "RandomBlockARM64Fetch", "RandomBlockARM64Strict", "RandomBlockLocals",
     "ScoreDeliveryARM64Segments", "ScoreMeshLeaveARM64Segments", "ShellEventARM64Call",
     "ShellEventRISCV64Path", "ShuffleARM64Fetch",),
    ("BehaviourPenaltyRISCV64Fields", "BehaviourPenaltyRISCV64FinitePath",
     "BehaviourPenaltyRISCV64Schedule", "BehaviourPenaltyRISCV64Sort", "BehaviourPenaltyX86_64Add",
     "DecayRISCV64Discard", "DecayRISCV64Invariants", "GSSendGraftWords",
     "IdxFindRISCV64Observations", "IdxFindRISCV64Scalar", "IdxFindX86_64Equal",
     "KeepOutboundRISCV64Steps", "KeepOutboundX86_64Ranges", "OnStreamCloseRISCV64Observations",
     "OnStreamCloseRISCV64Scalar", "PeerReleaseARM64Equal", "PeerReleaseRISCV64Observations",
     "PeerReleaseRISCV64Scalar", "PromiseDropPeerRISCV64Control", "RandomBelowARM64Steps",
     "RandomBelowGeometry", "RandomBlockARM64Steps", "ScoreDeliveryARM64Number",
     "ShellEventARM64Equal", "ShellEventRISCV64Observations", "ShellEventRISCV64Scalar",),
    ("ActionReserveARM64Equal", "BehaviourPenaltyRISCV64Entry",
     "BehaviourPenaltyRISCV64FiniteReference", "BehaviourPenaltyRISCV64Invariants",
     "DecayRISCV64Loads", "DecayRISCV64Pack", "DecayRISCV64Tail", "GSSendGraftSpan",
     "IdxFindRISCV64Ops", "KeepOutboundRISCV64Access", "KeepOutboundX86_64Memory",
     "OnStreamCloseRISCV64Store", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",
     "PeerReleaseRISCV64Ops", "PeerReleaseRISCV64State", "PromiseDropPeerRISCV64Arithmetic",
     "PromiseDropPeerRISCV64Data", "PromiseDropPeerRISCV64Schedule", "RandomBelowARM64Round",
     "RandomBelowFrame", "RandomBlockARM64Save", "ScoreDeliveryARM64Min", "ScoreDeliveryX86_64Number",
     "ScoreMeshLeaveRISCV64Align", "ShellEventRISCV64Branches", "ShellEventRISCV64Ops",),
    ("BehaviourPenaltyRISCV64Loads", "BehaviourPenaltyRISCV64Numeric", "BehaviourPenaltyRISCV64Tail",
     "CandidatesX86_64Memory", "DecayRISCV64Middle", "DecayRISCV64RoundMath", "GSAllocARM64Memory",
     "HeapFreeARM64Memory", "HeapFreeRISCV64Memory", "IdxDelX86_64Memory",
     "KeepOutboundRISCV64Memory", "OnStreamCloseRISCV64Return", "PeerEvictX86_64Setup",
     "PeerReleaseRISCV64Store", "PromiseDropPeerRISCV64Memory", "PromiseDropPeerRISCV64Start",
     "RandomBelowARM64Loop", "RandomBelowStore", "RandomBlockARM64Prefix", "ScoreDeliveryARM64Found",
     "ScoreDeliveryX86_64Found", "ScoreDeliveryX86_64Min", "ScoreInvalidRISCV64Ops",
     "ScoreMeshLeaveRISCV64Finite", "ScoreRejectedRISCV64CounterTail", "ShellEventRISCV64Setup",
     "ShellEventRISCV64Store", "ShuffleGeometry",),
    ("BehaviourPenaltyRISCV64Middle", "CandidatesX86_64Data", "DecayRISCV64Nonzero",
     "GSAllocARM64Back", "GSAllocARM64Safe", "GSAllocX86_64Memory", "HeapFreeARM64ABI",
     "HeapFreeARM64Entry", "HeapFreeARM64Flags", "HeapFreeARM64Probe", "HeapFreeARM64Top",
     "HeapFreeRISCV64Ops", "HeapFreeX86_64Memory", "IdxDelX86_64Frame",
     "KeepOutboundRISCV64BranchOps", "KeepOutboundRISCV64Move", "KeepOutboundRISCV64Spill",
     "OnStreamCloseRISCV64Ops", "PeerReleaseRISCV64Return", "PromiseDropPeerRISCV64Properties",
     "RandomBlockARM64Jump", "ScoreDeliveryARM64Memory", "ScoreDeliveryX86_64Memory",
     "ScoreInvalidRISCV64Recorded", "ScoreMeshLeaveRISCV64Flow", "ShellEventRISCV64Return",
     "ShuffleSwap",),
    ("BehaviourPenaltyRISCV64Call", "CandidatesX86_64Flow", "DecayRISCV64Call", "GSAllocARM64Advance",
     "GSAllocARM64Exhausted", "GSAllocARM64Finish", "GSAllocARM64Grow", "GSAllocARM64Init",
     "GSAllocARM64Ready", "GSAllocARM64Split", "GSAllocARM64Start", "GSAllocARM64Take",
     "GSAllocARM64TakeNext", "GSAllocARM64Toolarge", "GSAllocX86_64Back", "GSAllocX86_64Safe",
     "HeapFreeARM64Detach00", "HeapFreeARM64Detach01", "HeapFreeARM64Detach10",
     "HeapFreeARM64Detach11", "HeapFreeARM64Insert0", "HeapFreeARM64Insert1", "HeapFreeARM64Setup",
     "HeapFreeRISCV64Recorded", "HeapFreeX86_64Begin0", "HeapFreeX86_64Begin1",
     "HeapFreeX86_64Insert0", "HeapFreeX86_64Insert1", "HeapFreeX86_64Leave", "HeapFreeX86_64Parts",
     "HeapFreeX86_64Probe0", "HeapFreeX86_64Probe1", "HeapFreeX86_64Setup", "HeapFreeX86_64Top0",
     "HeapFreeX86_64Top1", "IdxDelX86_64Init", "IdxDelX86_64Rounds", "KeepOutboundRISCV64Saved",
     "PeerReleaseRISCV64Loop", "PromiseDropPeerRISCV64Branch", "RandomBlockARM64Tail",
     "ScoreInvalidRISCV64Branch", "ScoreMeshLeaveRISCV64HiddenSteps", "ScoreMeshLeaveRISCV64NanSteps",
     "ScoreMeshLeaveRISCV64PackSteps", "ScoreMeshLeaveRISCV64ShiftSteps",
     "ScoreMeshLeaveRISCV64SplitSteps", "ScoreMeshLeaveRISCV64SumSteps",
     "ScoreRejectedRISCV64CounterCall", "ShellEventRISCV64Loop", "ShuffleRound",),
    ("BehaviourPenaltyRISCV64Equal", "DecayRISCV64Equal", "GSAllocARM64Equal", "GSAllocX86_64Advance",
     "GSAllocX86_64Exhausted", "GSAllocX86_64Finish", "GSAllocX86_64Grow", "GSAllocX86_64Init",
     "GSAllocX86_64Ready", "GSAllocX86_64Split", "GSAllocX86_64Start", "GSAllocX86_64Take",
     "GSAllocX86_64TakeNext", "GSAllocX86_64Toolarge", "HeapFreeARM64Walk", "HeapFreeRISCV64Branch",
     "HeapFreeRISCV64Scalar", "HeapFreeX86_64Detach00", "HeapFreeX86_64Detach01",
     "HeapFreeX86_64Detach10", "HeapFreeX86_64Detach11", "HeapFreeX86_64Promote", "IdxDelX86_64Bytes",
     "KeepOutboundRISCV64Data", "PeerReleaseRISCV64Setup", "PromiseDropPeerRISCV64Iteration",
     "RandomBlockARM64Verified", "ScoreMeshLeaveRISCV64Pack", "ScoreMeshLeaveRISCV64Shift",
     "ShellEventRISCV64Call", "ShufflePass",),
    ("GSAllocX86_64Equal", "GSRpcARM64Memory", "HeapFreeARM64Equal", "HeapFreeRISCV64Loop",
     "HeapFreeX86_64Walk", "IdxDelX86_64Hash", "KeepOutboundRISCV64Restore", "PeerReleaseRISCV64Call",
     "PromiseDropPeerRISCV64Loop", "RandomBlockARM64Equal", "ScoreDecayRISCV64RegisterFile",
     "ScoreMeshLeaveRISCV64Normalize", "ShellEventRISCV64Equal", "ShuffleAccess",),
    ("ActionReserveRISCV64Equal", "GSPushARM64Memory", "GSRpcARM64Read", "HeapFreeRISCV64Begin0",
     "HeapFreeRISCV64Begin1", "HeapFreeRISCV64Choose0", "HeapFreeRISCV64Choose1",
     "HeapFreeRISCV64Detach00", "HeapFreeRISCV64Detach01", "HeapFreeRISCV64Detach10",
     "HeapFreeRISCV64Detach11", "HeapFreeRISCV64Insert0", "HeapFreeRISCV64Insert1",
     "HeapFreeRISCV64Probe0", "HeapFreeRISCV64Probe1", "HeapFreeRISCV64Promote",
     "HeapFreeRISCV64Setup", "HeapFreeRISCV64Top0", "HeapFreeRISCV64Top1", "HeapFreeX86_64Equal",
     "IdxDelX86_64Start", "KeepOutboundRISCV64Return", "PeerReleaseRISCV64Equal",
     "PromiseDropPeerRISCV64Equal", "RandomBelowARM64Reads", "ScoreMeshLeaveRISCV64Arithmetic",
     "ShuffleARM64Writes",),
    ("ChunkTakeX86_64Memory", "GSPushARM64Setup", "GSRpcARM64Init", "HeapFreeRISCV64Walk",
     "IdxDelX86_64Probe", "KeepOutboundRISCV64Control", "RandomBelowARM64Child",
     "ScoreMeshLeaveRISCV64Unpack",),
    ("ChunkTakeX86_64Setup", "GSPushARM64Call", "GSRpcARM64Lengths", "HeapFreeRISCV64Finish",
     "IdxDelX86_64Occupied", "KeepOutboundRISCV64Branch", "RandomBelowARM64Grants",
     "ScoreMeshLeaveRISCV64Nan",),
    ("ChunkTakeX86_64Call", "GSPushARM64Restore", "GSRpcARM64Before", "HeapFreeRISCV64Safety",
     "IdxDelX86_64Finish", "IdxDelX86_64Jumps", "KeepOutboundRISCV64LoopState",
     "RandomBelowARM64Start", "ScoreMeshLeaveRISCV64Add",),
    ("ChunkTakeX86_64Restore", "GSPushARM64Probe", "GSRpcARM64Call", "HeapFreeRISCV64Equal",
     "IdxDelX86_64Advance", "KeepOutboundRISCV64CellOps", "RandomBelowARM64Setup",),
    ("ChunkTakeX86_64Held", "GSPushARM64Tag", "GSRpcARM64Resume", "IdxDelX86_64Move",
     "RandomBelowARM64Tail", "ScoreInvalidRISCV64Finish",),
    ("ChunkTakeX86_64Start", "GSPushARM64Peer", "GSRpcARM64Check", "IdxDelX86_64Sides",
     "RandomBelowARM64Covered", "ScoreInvalidRISCV64Absent", "ScoreInvalidRISCV64Disabled",
     "ScoreInvalidRISCV64Empty", "ScoreInvalidRISCV64Found",),
    ("ChunkTakeX86_64Copy", "GSPushARM64Size", "GSRpcARM64Bytes", "GossipPeerDownRISCV64Promise",
     "IdxDelX86_64Choose", "RandomBelowARM64Verified", "ScoreInvalidRISCV64Safe",
     "ScoreRejectedRISCV64CounterAbsent", "ScoreRejectedRISCV64CounterDisabled",
     "ScoreRejectedRISCV64CounterEmpty",),
    ("ChunkTakeX86_64Loop", "GSPushARM64Gates", "GSRpcARM64Emit", "IdxDelX86_64Traverse",
     "RandomBelowARM64Equal", "ScoreInvalidRISCV64Equal",),
    ("ChunkTakeX86_64Book", "GSPushARM64Release", "GSRpcARM64Key", "IdxDelX86_64Verify",
     "ScoreRejectedRISCV64CounterSkip", "ShuffleARM64Block",),
    ("ChunkTakeX86_64Partial", "ChunkTakeX86_64Release", "GSPushARM64Chunk", "GSRpcARM64Phase",
     "IdxDelX86_64Equal", "ScoreRejectedRISCV64Counter", "ShuffleARM64Child",),
    ("ChunkTakeX86_64Equal", "GSPushARM64Attach", "GSRpcARM64Restore",
     "GossipPeerDownRISCV64Boundary", "MeshRemoveRISCV64Boundary", "ScoreMeshLeaveRISCV64Boundary",
     "ShuffleARM64Grants", "StreamQueueX86_64Memory",),
    ("GSPushARM64Equal", "GSRpcARM64Equal", "GossipPeerDownRISCV64Memory", "MeshRemoveRISCV64Memory",
     "MplexEmitX86_64Deterministic", "ScoreMeshLeaveRISCV64Memory", "ShuffleARM64Invoke",),
    ("GSSendGraftARM64Memory", "GossipPeerDownRISCV64Ops", "MeshRemoveRISCV64Ops",
     "MplexEmitX86_64Invoke", "ScoreMeshLeaveRISCV64Ops", "ShuffleARM64Steps",),
    ("GSSendGraftARM64Init", "GossipPeerDownRISCV64Recorded", "GossipPeerDownRISCV64View",
     "MeshRemoveRISCV64Recorded", "MplexEmitX86_64Space", "ScoreMeshLeaveRISCV64Recorded",
     "ShuffleARM64Test",),
    ("GSSendGraftARM64Call", "GSSendGraftARM64Lengths", "GossipPeerDownRISCV64Begin",
     "GossipPeerDownRISCV64Branch", "MeshRemoveRISCV64Frame", "MplexEmitX86_64Applied",
     "MplexEmitX86_64Receipt", "ScoreMeshLeaveARM64Memory", "ScoreMeshLeaveRISCV64Branch",
     "ScoreMeshLeaveRISCV64Frame",),
    ("GSSendGraftARM64Before", "GSSendGraftARM64Reserve", "GossipPeerDownRISCV64Enter",
     "MeshRemoveRISCV64Delta", "MplexEmitX86_64Bridge", "ScoreMeshLeaveARM64Absent",
     "ScoreMeshLeaveARM64Disabled", "ScoreMeshLeaveARM64Empty", "ScoreMeshLeaveARM64Met",
     "ScoreMeshLeaveARM64Outside", "ScoreMeshLeaveARM64Penalty", "ScoreMeshLeaveARM64Young",
     "ScoreMeshLeaveRISCV64Delta", "ScoreMeshLeaveRISCV64Window",),
    ("GSSendGraftARM64Read", "GossipPeerDownRISCV64Slots", "MeshRemoveRISCV64Begin",
     "MplexEmitX86_64Storage", "ScoreMeshLeaveARM64Equal", "ScoreMeshLeaveRISCV64CSR",
     "ScoreMeshLeaveRISCV64Retire", "ScoreMeshLeaveRISCV64Transfer",),
    ("GSSendGraftARM64Check", "GossipPeerDownRISCV64Delta", "MeshRemoveRISCV64Entry",
     "MplexEmitX86_64Spills", "ScoreMeshLeaveRISCV64Child", "ScoreMeshLeaveRISCV64Moves",),
    ("GSSendGraftARM64Fill", "GossipPeerDownRISCV64Resume", "MplexEmitX86_64Invariant",
     "ScoreMeshLeaveRISCV64Walk",),
    ("GSSendGraftARM64Bytes", "GSSendGraftARM64Trace", "GossipPeerDownRISCV64Flow",
     "MplexEmitX86_64Carry", "ScoreMeshLeaveRISCV64Stage",),
    ("GSSendGraftARM64Emit", "GSSendGraftARM64Resume", "GossipPeerDownRISCV64Tests",
     "MplexEmitX86_64Observations", "ScoreMeshLeaveRISCV64Absent", "ScoreMeshLeaveRISCV64Arguments",
     "ScoreMeshLeaveRISCV64BadFirst", "ScoreMeshLeaveRISCV64BadSecond",
     "ScoreMeshLeaveRISCV64Compare", "ScoreMeshLeaveRISCV64Disabled", "ScoreMeshLeaveRISCV64Empty",
     "ScoreMeshLeaveRISCV64FirstPass", "ScoreMeshLeaveRISCV64Invalid",
     "ScoreMeshLeaveRISCV64LastPass", "ScoreMeshLeaveRISCV64MinusNo", "ScoreMeshLeaveRISCV64MinusYes",
     "ScoreMeshLeaveRISCV64OppositeNo", "ScoreMeshLeaveRISCV64OppositeYes",
     "ScoreMeshLeaveRISCV64Outside", "ScoreMeshLeaveRISCV64PlusNo", "ScoreMeshLeaveRISCV64PlusYes",
     "ScoreMeshLeaveRISCV64Reload", "ScoreMeshLeaveRISCV64Restore", "ScoreMeshLeaveRISCV64SetUp",
     "ScoreMeshLeaveRISCV64Test", "ScoreMeshLeaveRISCV64WriteBack", "ScoreMeshLeaveRISCV64Young",
     "ScoreMeshLeaveRISCV64Zeros",),
    ("GSSendGraftARM64Targets", "GossipPeerDownRISCV64Prepare", "MplexEmitX86_64Flags",
     "ScoreMeshLeaveRISCV64Start",),
    ("GSSendGraftARM64Key", "ScoreMeshLeaveRISCV64Safe", "ScoreMeshLeaveX86_64Memory",),
    ("GSSendGraftARM64Copy", "ScoreMeshLeaveRISCV64Entry", "ScoreMeshLeaveRISCV64Loop",
     "ScoreMeshLeaveX86_64Absent", "ScoreMeshLeaveX86_64Disabled", "ScoreMeshLeaveX86_64Empty",
     "ScoreMeshLeaveX86_64Met", "ScoreMeshLeaveX86_64Outside", "ScoreMeshLeaveX86_64Penalty",
     "ScoreMeshLeaveX86_64Young",),
    ("GSSendGraftARM64CopyRun", "ScoreMeshLeaveRISCV64Decision", "ScoreMeshLeaveRISCV64Storage",
     "ScoreMeshLeaveX86_64Equal",),
    ("GSSendGraftARM64Queue", "MeshRemoveX86_64Memory", "ScoreMeshLeaveRISCV64Prepare",),
    ("GSSendGraftARM64Send", "GossipPeerDownX86_64Memory", "MeshRemoveX86_64Begin",
     "ScoreMeshLeaveRISCV64Post", "ScoreMeshLeaveRISCV64Select", "ScoreMeshLeaveRISCV64Unique",),
    ("GSSendGraftARM64Body", "GossipPeerDownX86_64Begin", "MeshRemoveX86_64Called",
     "ScoreMeshLeaveRISCV64Verified",),
    ("GSSendGraftARM64Restore", "GossipPeerDownX86_64Enter", "MeshRemoveX86_64Data",
     "ScoreMeshLeaveRISCV64Equal",),
    ("GSSendGraftARM64Equal", "GossipPeerDownX86_64Slots", "MeshRemoveRISCV64Called",
     "MeshRemoveX86_64Restore",),
    ("GossipPeerDownX86_64Promise", "MeshRemoveARM64Memory", "MeshRemoveRISCV64Data",
     "MeshRemoveX86_64Equal",),
    ("GossipPeerDownARM64Memory", "GossipPeerDownX86_64Flow", "MeshRemoveARM64Begin",
     "MeshRemoveRISCV64Ready",),
    ("GossipPeerDownARM64Begin", "GossipPeerDownX86_64Prepare", "MeshRemoveARM64Called",
     "MeshRemoveRISCV64Finish",),
    ("GossipPeerDownARM64Enter", "GossipPeerDownX86_64Nested", "MeshRemoveARM64Data",
     "MeshRemoveRISCV64Equal",),
    ("GossipPeerDownARM64Slots", "GossipPeerDownRISCV64Nested", "GossipPeerDownX86_64Called",
     "MeshRemoveARM64Restore",),
    ("GossipPeerDownARM64Promise", "GossipPeerDownRISCV64Called", "GossipPeerDownX86_64Counters",
     "MeshRemoveARM64Equal",),
    ("GossipPeerDownARM64Flow", "GossipPeerDownRISCV64Counters", "GossipPeerDownX86_64Row",),
    ("GossipPeerDownARM64Prepare", "GossipPeerDownRISCV64Row", "GossipPeerDownX86_64Advance",),
    ("GossipPeerDownARM64Nested", "GossipPeerDownRISCV64Advance", "GossipPeerDownX86_64Restore",),
    ("GossipPeerDownARM64Called", "GossipPeerDownRISCV64Restore", "GossipPeerDownX86_64Plan",),
    ("GossipPeerDownARM64Counters", "GossipPeerDownRISCV64Plan", "GossipPeerDownX86_64Leave",),
    ("GossipPeerDownARM64Row", "GossipPeerDownRISCV64Leave", "GossipPeerDownX86_64Process",),
    ("GossipPeerDownARM64Advance", "GossipPeerDownRISCV64Process", "GossipPeerDownX86_64Loop",),
    ("GossipPeerDownARM64Restore", "GossipPeerDownRISCV64Loop", "GossipPeerDownX86_64Bounds",),
    ("GossipPeerDownARM64Plan", "GossipPeerDownRISCV64Bounds", "GossipPeerDownX86_64Complete",),
    ("GossipPeerDownARM64Leave", "GossipPeerDownRISCV64Complete", "GossipPeerDownX86_64Equal",),
    ("GossipPeerDownARM64Process", "GossipPeerDownRISCV64Equal",),
    ("GossipPeerDownARM64Loop",),
    ("GossipPeerDownARM64Bounds",),
    ("GossipPeerDownARM64Complete",),
    ("GossipPeerDownARM64Equal",),
)
EXPECTED = (
    ("Models/BehaviourPenaltyARM64", "Models/BehaviourPenaltyX86_64", "Models/CopyRISCV64",
     "Models/DecayImage", "Models/HandleX86_64", "Models/IdxFindRISCV64", "Models/KeepOutboundX86_64",
     "Models/ListOutboundX86_64", "Models/MplexHeaderX86_64", "Models/MsPutRISCV64",
     "Models/MuxRstRISCV64", "Models/OnStreamCloseRISCV64", "Models/PeerConnsRISCV64",
     "Models/PeerReleaseRISCV64", "Models/QStreamOfRISCV64", "Models/RISCV64FFlags",
     "Models/ShellEventRISCV64", "Models/StreamHandleRISCV64", "Models/TopicTidyRISCV64",
     "Models/VarintGetX86_64", "Models/VarintPutARM64", "Reference/AppStream",
     "Reference/BehaviourPenalty", "Reference/Copy", "Reference/Decay", "Reference/GsReady",
     "Reference/Hash", "Reference/HeapFree", "Reference/IdLess", "Reference/IdxAdd",
     "Reference/KeepOutbound", "Reference/McArgs", "Reference/McSent", "Reference/MplexHeader",
     "Reference/MsPut", "Reference/MuxRst", "Reference/PBSize", "Reference/PeerOther",
     "Reference/PeerRelease", "Reference/PeerTopicAt", "Reference/PromiseDropPeer",
     "Reference/QStreamBind", "Reference/RandomBlock", "Reference/SeenArgs",
     "Reference/SeenDelivered", "Reference/ShellClock", "Reference/ShellEvent",
     "Reference/ShellLayout", "Reference/SortScore", "Reference/TopicAt", "Reference/TopicTidy",
     "Reference/VarintGet", "Requirements/QEventRISCV64Equal", "Requirements/VarintPutX86_64",),
    ("Models/BehaviourPenaltyRISCV64", "Models/Copy", "Models/DecayRISCV64", "Models/IdxAddARM64",
     "Models/McSentX86_64", "Models/MplexHeaderARM64", "Models/MsPutX86_64",
     "Models/MuxRstRISCV64RAM", "Models/PeerOtherX86_64", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/PromiseDropPeerARM64", "Models/PromiseDropPeerRISCV64",
     "Models/PromiseDropPeerX86_64", "Models/RandomBlockPack", "Models/SeenDeliveredARM64",
     "Models/ShellClockX86_64Linux", "Models/ShellEventARM64", "Models/ShellEventX86_64",
     "Models/VarintGet", "Proofs/CopyRISCV64Decode", "Proofs/HandleX86_64Steps", "Proofs/MplexHeader",
     "Proofs/TopicTidyRISCV64Decode", "Proofs/VarintGetReference", "Reference/ActionReserve",
     "Reference/Candidates", "Reference/ChunkTake", "Reference/GSAlloc", "Reference/GSPush",
     "Reference/IdxFind", "Reference/OnStreamClose", "Reference/Params", "Reference/PeerEvict",
     "Reference/QStreamOf", "Reference/RandomBelow", "Reference/StreamReset", "Reference/TopicFind",
     "Requirements/BehaviourPenaltyARM64", "Requirements/BehaviourPenaltyX86_64",
     "Requirements/HeapFree", "Requirements/IdLessRISCV64", "Requirements/ListOutboundX86_64",
     "Requirements/SortScore",),
    ("Models/BehaviourPenaltyRISCV64Scalar", "Models/CandidatesX86_64", "Models/CopyARM64",
     "Models/CopyRISCV64Contract", "Models/CopyX86_64", "Models/DecayRISCV64Scalar",
     "Models/HeapFreeARM64", "Models/IdLessRISCV64Schedule", "Models/IdxAddARM64Contract",
     "Models/IdxFindRISCV64Contract", "Models/IdxFindX86_64", "Models/MsPutRISCV64Contract",
     "Models/OnStreamCloseARM64", "Models/OnStreamCloseRISCV64Contract", "Models/OnStreamCloseX86_64",
     "Models/PBVarint", "Models/PeerReleaseARM64Contract", "Models/PeerReleaseRISCV64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/PromiseDropPeerX86_64Contract",
     "Models/RandomBelowARM64", "Models/RandomBlockARM64", "Models/RandomBlockMaterial",
     "Models/SeenDeliveredARM64Contract", "Models/ShellEventARM64Contract",
     "Models/ShellEventRISCV64Contract", "Models/ShellEventX86_64Contract", "Models/TopicFindX86_64",
     "Proofs/Copy", "Proofs/CopyRISCV64Scalar", "Proofs/MplexHeaderX86_64",
     "Proofs/TopicTidyRISCV64Steps", "Proofs/VarintGetLoop", "Reference/IdxDel",
     "Reference/MplexEmit", "Reference/ScoreDelivery", "Reference/ScoreInvalid",
     "Reference/ScoreMeshLeave", "Reference/SeenFind", "Reference/Shuffle", "Reference/StreamQueue",
     "Requirements/BehaviourPenaltyARM64Equal", "Requirements/BehaviourPenaltyX86_64Equal",
     "Requirements/Candidates", "Requirements/ChunkTake", "Requirements/GSAlloc",
     "Requirements/GSPush", "Requirements/KeepOutboundRISCV64", "Requirements/KeepOutboundX86_64",
     "Requirements/MuxRstRISCV64", "Requirements/PromiseDropPeerRISCV64",
     "Requirements/QStreamOfRISCV64", "Requirements/StreamReset",),
    ("Models/CopyARM64Trace", "Models/CopyX86_64Access", "Models/HeapFreeRISCV64",
     "Models/HeapFreeX86_64", "Models/IdxDelX86_64", "Models/IdxFindRISCV64Schedule",
     "Models/IdxFindX86_64Contract", "Models/MsPutRISCV64Schedule", "Models/MuxRstRISCV64Schedule",
     "Models/OnStreamCloseARM64Contract", "Models/OnStreamCloseRISCV64Schedule",
     "Models/OnStreamCloseX86_64Contract", "Models/PBHead", "Models/PeerEvictARM64",
     "Models/PeerEvictX86_64", "Models/PeerReleaseRISCV64Schedule",
     "Models/PromiseDropPeerARM64Contract", "Models/QStreamOfRISCV64Schedule",
     "Models/RandomBlockARM64Call", "Models/RandomBlockGeometry", "Models/ScoreInvalidRISCV64",
     "Models/ScoreMeshLeaveRISCV64", "Models/ShellEventRISCV64Schedule", "Models/ShuffleARM64",
     "Models/TopicFindX86_64Contract", "Proofs/CopyARM64Steps", "Proofs/CopyLayout",
     "Proofs/CopyRISCV64Fetch", "Proofs/MplexHeaderX86_64Concurrency", "Proofs/VarintGetX86_64",
     "Reference/MeshRemove", "Reference/PBVarint", "Requirements/ActionReserveARM64Equal",
     "Requirements/ActionReserveX86_64Equal", "Requirements/BehaviourPenaltyRISCV64",
     "Requirements/CopyRISCV64Equal", "Requirements/DecayRISCV64", "Requirements/IdxDel",
     "Requirements/KeepOutboundRISCV64Access", "Requirements/KeepOutboundX86_64Entry",
     "Requirements/MplexEmit", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal", "Requirements/PromiseDropPeerRISCV64Equal",
     "Requirements/PromiseDropPeerX86_64Equal", "Requirements/ScoreDelivery",
     "Requirements/ScoreInvalid", "Requirements/ScoreMeshLeave", "Requirements/ShellEventARM64Equal",
     "Requirements/ShellEventX86_64Equal", "Requirements/StreamQueue",),
    ("Models/CandidatesX86_64Contract", "Models/CopyARM64Contract", "Models/CopyX86_64Contract",
     "Models/HeapFreeARM64Contract", "Models/HeapFreeRISCV64Contract",
     "Models/HeapFreeX86_64Contract", "Models/MeshRemoveRISCV64", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Models/RandomBlockARM64Entry", "Models/RandomBlockBounds",
     "Models/TopicGetScanX86_64", "Proofs/CopyRISCV64Branches", "Proofs/VarintGetX86_64Replay",
     "Reference/GossipPeerDown", "Reference/PBHead", "Requirements/ActionReserveRISCV64Equal",
     "Requirements/BehaviourPenaltyRISCV64Execution", "Requirements/DecayRISCV64Equal",
     "Requirements/IdxFindX86_64Equal", "Requirements/MeshRemove", "Requirements/MplexEmitPrefix",
     "Requirements/MplexHeaderX86_64Equal", "Requirements/MsPutRISCV64Equal",
     "Requirements/OnStreamCloseARM64Equal", "Requirements/OnStreamCloseRISCV64Equal",
     "Requirements/OnStreamCloseX86_64Equal", "Requirements/PeerReleaseRISCV64Equal",
     "Requirements/PromiseDropPeerARM64Equal", "Requirements/ShellEventRISCV64Equal",),
    ("Models/CandidatesX86_64Trace", "Models/ChunkTakeX86_64", "Models/GSAllocARM64",
     "Models/GSAllocX86_64", "Models/GSPushARM64", "Models/GossipPeerDownARM64",
     "Models/GossipPeerDownRISCV64", "Models/GossipPeerDownX86_64", "Models/HeapFreeARM64Path",
     "Models/HeapFreeRISCV64Path", "Models/MeshRemoveARM64", "Models/MeshRemoveX86_64",
     "Models/RandomBelowGeometry", "Models/RandomBlockARM64Trace", "Models/ScoreDeliveryARM64",
     "Models/ScoreDeliveryX86_64", "Models/ScoreMeshLeaveARM64", "Models/ScoreMeshLeaveX86_64",
     "Models/StreamQueueX86_64", "Models/StreamResetARM64", "Models/StreamResetX86_64",
     "Models/TopicGetScanX86_64Contract", "Proofs/CopyARM64Trace", "Proofs/CopyRISCV64Memory",
     "Proofs/CopyX86_64Steps", "Proofs/MplexHeaderX86_64Equal", "Proofs/VarintGetX86_64Terminal",
     "Reference/GSRpc", "Reference/PBBytes", "Reference/PeerDown",
     "Requirements/BehaviourPenaltyRISCV64Equal", "Requirements/CopyARM64Equal",
     "Requirements/CopyX86_64Equal", "Requirements/GossipPeerDown",
     "Requirements/HeapFreeX86_64Equal", "Requirements/MplexEmitMemory",),
    ("Models/ChunkTakeX86_64Contract", "Models/GSPushARM64Contract", "Models/GSRpcARM64",
     "Models/PBBytesX86_64", "Models/PeerDownARM64", "Models/PeerDownRISCV64",
     "Models/PeerDownX86_64", "Models/RandomBelowBounds", "Models/ScoreInvalidRISCV64Contract",
     "Models/ShuffleGeometry", "Models/StreamResetARM64Contract", "Models/StreamResetX86_64Contract",
     "Proofs/CopyARM64Loop", "Proofs/CopyRISCV64Retire", "Proofs/CopyX86_64Trace",
     "Proofs/VarintGetX86_64Payload", "Reference/GSSendGraft", "Requirements/GSRpc",
     "Requirements/GossipPeerDownView", "Requirements/HeapFreeARM64Equal",
     "Requirements/HeapFreeRISCV64Equal", "Requirements/MplexEmitCalls", "Requirements/PBBytes",
     "Requirements/RandomBlockARM64Equal",),
    ("Models/GSAllocARM64Contract", "Models/GSAllocX86_64Contract", "Models/GSSendGraftARM64",
     "Models/IdxDelX86_64Contract", "Models/PBBytesX86_64Contract", "Models/RandomBelowARM64Trace",
     "Models/ScoreDeliveryARM64Contract", "Models/ScoreDeliveryX86_64Contract",
     "Models/ScoreMeshLeaveARM64Contract", "Models/ScoreMeshLeaveX86_64Contract",
     "Proofs/CopyARM64Memory", "Proofs/CopyRISCV64RAM", "Proofs/CopyX86_64AccessBasic",
     "Requirements/ChunkTakeX86_64Equal", "Requirements/GSPushARM64Equal", "Requirements/GSSendGraft",
     "Requirements/MplexEmitReceipts", "Requirements/PeerDown",
     "Requirements/ScoreInvalidRISCV64Equal",),
    ("Models/GSRpcARM64Contract", "Models/IdxDelX86_64Schedule", "Models/MplexEmitX86_64",
     "Models/RandomBelowARM64Entry", "Models/ScoreMeshLeaveRISCV64Contract", "Proofs/CopyARM64Finish",
     "Proofs/CopyRISCV64Registers", "Proofs/CopyX86_64Loop", "Requirements/GSAllocARM64Equal",
     "Requirements/GSAllocX86_64Equal", "Requirements/MplexEmitBoundary",
     "Requirements/PBBytesX86_64Equal", "Requirements/ScoreMeshLeaveARM64Equal",
     "Requirements/ScoreMeshLeaveX86_64Equal",),
    ("Models/GSSendGraftARM64Contract", "Models/MeshRemoveARM64Contract",
     "Models/MeshRemoveX86_64Contract", "Models/MplexEmitX86_64Segments",
     "Models/StreamQueueX86_64Contract", "Proofs/CopyARM64Frame", "Proofs/CopyRISCV64Transfer",
     "Proofs/CopyX86_64Finish", "Requirements/GSRpcARM64Equal", "Requirements/IdxDelX86_64Equal",
     "Requirements/RandomBelowARM64Equal", "Requirements/ScoreMeshLeaveRISCV64Equal",),
    ("Models/GSSendGraftARM64Run", "Models/MeshRemoveRISCV64Contract", "Models/MplexEmitX86_64Trace",
     "Models/ShuffleARM64Trace", "Models/StreamQueueX86_64Schedule", "Proofs/CopyARM64Entry",
     "Proofs/CopyRISCV64Path", "Proofs/CopyX86_64Entry", "Requirements/MeshRemoveARM64Equal",
     "Requirements/MeshRemoveX86_64Equal",),
    ("Models/GossipPeerDownARM64Contract", "Models/GossipPeerDownX86_64Contract",
     "Models/MplexEmitX86_64Memory", "Models/PeerDownARM64Contract", "Models/PeerDownX86_64Contract",
     "Models/ShuffleARM64Entry", "Proofs/CopyARM64Validate", "Proofs/CopyRISCV64LoopTail",
     "Proofs/CopyRISCV64Trace", "Proofs/CopyX86_64Guards", "Requirements/GSSendGraftARM64Equal",
     "Requirements/MeshRemoveRISCV64Equal", "Requirements/StreamQueueX86_64Equal",),
    ("Models/GossipPeerDownARM64Entry", "Models/GossipPeerDownRISCV64Contract",
     "Models/GossipPeerDownX86_64Entry", "Models/MplexEmitX86_64Calls", "Models/ShuffleARM64Call",
     "Proofs/CopyARM64Plan", "Proofs/CopyRISCV64LoopMemory", "Proofs/CopyX86_64Room",),
    ("Models/GossipPeerDownARM64Trace", "Models/GossipPeerDownRISCV64Trace",
     "Models/GossipPeerDownX86_64Trace", "Models/MplexEmitX86_64Space", "Proofs/CopyARM64Call",
     "Proofs/CopyRISCV64Boundary", "Proofs/CopyX86_64Validate",),
    ("Models/GossipPeerDownARM64Scan", "Models/GossipPeerDownRISCV64Scan",
     "Models/GossipPeerDownX86_64Scan", "Models/MplexEmitX86_64Loan", "Proofs/CopyARM64Locality",
     "Proofs/CopyRISCV64Locality", "Proofs/CopyX86_64Frame",),
    ("Models/MplexEmitX86_64Contract", "Proofs/CopyARM64Schedule", "Proofs/CopyRISCV64LocalTransfer",
     "Proofs/CopyX86_64Access", "Requirements/GossipPeerDownARM64Equal",
     "Requirements/GossipPeerDownRISCV64Equal", "Requirements/GossipPeerDownX86_64Equal",),
    ("Models/PeerDownARM64Entry", "Models/PeerDownRISCV64Contract", "Models/PeerDownX86_64Entry",
     "Proofs/CopyARM64ScheduledCall", "Proofs/CopyRISCV64LocalScalar", "Proofs/CopyX86_64Call",),
    ("Models/PeerDownARM64Trace", "Models/PeerDownRISCV64Trace", "Models/PeerDownX86_64Trace",
     "Proofs/CopyARM64Rights", "Proofs/CopyRISCV64LocalPath", "Proofs/CopyX86_64Memory",),
    ("Proofs/CopyARM64TraceBounds", "Proofs/CopyRISCV64FramedSteps", "Proofs/CopyRISCV64Schedule",
     "Proofs/CopyX86_64Shadow", "Requirements/PeerDownARM64Closing",
     "Requirements/PeerDownRISCV64Closing", "Requirements/PeerDownX86_64Closing",),
    ("Proofs/CopyARM64Equal", "Proofs/CopyRISCV64Descriptor", "Proofs/CopyX86_64Locality",
     "Requirements/PeerDownARM64Publication", "Requirements/PeerDownRISCV64Publication",
     "Requirements/PeerDownX86_64Publication",),
    ("Proofs/CopyRISCV64Pointers", "Proofs/CopyX86_64Schedule", "Requirements/PeerDownARM64Equal",
     "Requirements/PeerDownRISCV64Equal", "Requirements/PeerDownX86_64Equal",),
    ("Proofs/CopyRISCV64FramedTransfer", "Proofs/CopyRISCV64Validate", "Proofs/CopyX86_64Bounds",),
    ("Proofs/CopyRISCV64Payload", "Proofs/CopyX86_64Equal",),
    ("Proofs/CopyRISCV64ByteLoop",),
    ("Proofs/CopyRISCV64WordLoop",),
    ("Proofs/CopyRISCV64Execute",),
    ("Proofs/CopyRISCV64Call",),
    ("Proofs/CopyRISCV64Reference",),
    ("Proofs/CopyRISCV64TraceBounds",),
    ("Proofs/CopyRISCV64ScheduledCall",),
    ("Proofs/CopyRISCV64Equal",),
)
SUBMISSION = (
    ("PeerDownARM64Steps", "PeerDownLayout", "PeerDownRISCV64Steps", "PeerDownX86_64Effects",),
    ("PeerDownARM64Segments", "PeerDownRISCV64Fetch", "PeerDownRecord", "PeerDownX86_64Steps",),
    ("PeerDownARM64Memory", "PeerDownRISCV64Boundary", "PeerDownSource", "PeerDownX86_64Segments",),
    ("PeerDownARM64Begin", "PeerDownBytes", "PeerDownRISCV64Memory", "PeerDownX86_64Memory",),
    ("PeerDownARM64Enter", "PeerDownClose", "PeerDownRISCV64Ops", "PeerDownX86_64Begin",),
    ("PeerDownARM64Slots", "PeerDownApart", "PeerDownRISCV64Recorded", "PeerDownX86_64Enter",),
    ("PeerDownARM64Gossip", "PeerDownRISCV64Branch", "PeerDownX86_64Slots",),
    ("PeerDownARM64Prepare", "PeerDownRISCV64Flow", "PeerDownX86_64Gossip",),
    ("PeerDownARM64Work", "PeerDownRISCV64Delta", "PeerDownX86_64Prepare",),
    ("PeerDownARM64Reserved", "PeerDownRISCV64Begin", "PeerDownX86_64Work",),
    ("PeerDownARM64Action", "PeerDownRISCV64View", "PeerDownX86_64Reserved",),
    ("PeerDownARM64Decision", "PeerDownRISCV64Enter", "PeerDownX86_64Action",),
    ("PeerDownARM64Source", "PeerDownRISCV64Slots", "PeerDownX86_64Decision",),
    ("PeerDownARM64Publish", "PeerDownRISCV64Gossip", "PeerDownX86_64Source",),
    ("PeerDownARM64CopyJob", "PeerDownRISCV64Prepare", "PeerDownX86_64Publish",),
    ("PeerDownARM64JobFrame", "PeerDownRISCV64Work", "PeerDownX86_64CopyJob",),
    ("PeerDownARM64Transport", "PeerDownRISCV64Reserved", "PeerDownX86_64JobFrame",),
    ("PeerDownARM64Descriptor", "PeerDownRISCV64Action", "PeerDownX86_64Transport",),
    ("PeerDownARM64Carry", "PeerDownRISCV64Decision", "PeerDownX86_64Descriptor",),
    ("PeerDownARM64Emit", "PeerDownRISCV64Source", "PeerDownX86_64Carry",),
    ("PeerDownARM64Unlink", "PeerDownRISCV64Publish", "PeerDownX86_64Emit",),
    ("PeerDownARM64Clean", "PeerDownRISCV64CopyJob", "PeerDownX86_64Unlink",),
    ("PeerDownARM64Choose", "PeerDownRISCV64JobFrame", "PeerDownX86_64Clean",),
    ("PeerDownARM64ReleaseJob", "PeerDownARM64Retain", "PeerDownRISCV64Transport",
     "PeerDownX86_64Choose",),
    ("PeerDownARM64Release", "PeerDownRISCV64Descriptor", "PeerDownX86_64ReleaseJob",
     "PeerDownX86_64Retain",),
    ("PeerDownARM64Restore", "PeerDownRISCV64Carry", "PeerDownX86_64Release",),
    ("PeerDownARM64Returning", "PeerDownRISCV64Emit", "PeerDownX86_64Restore",),
    ("PeerDownARM64Close", "PeerDownRISCV64Unlink", "PeerDownX86_64Returning",),
    ("PeerDownARM64Notify", "PeerDownRISCV64Clean", "PeerDownX86_64Close",),
    ("PeerDownARM64Unique", "PeerDownRISCV64Choose", "PeerDownX86_64Notify",),
    ("PeerDownARM64Bounds", "PeerDownRISCV64ReleaseJob", "PeerDownRISCV64Retain",
     "PeerDownX86_64Unique",),
    ("PeerDownARM64Determined", "PeerDownRISCV64Release", "PeerDownX86_64Bounds",),
    ("PeerDownARM64Verified", "PeerDownRISCV64Restore", "PeerDownX86_64Determined",),
    ("PeerDownARM64Equal", "PeerDownRISCV64Returning", "PeerDownX86_64Verified",),
    ("PeerDownRISCV64Close", "PeerDownX86_64Equal",),
    ("PeerDownRISCV64Notify",),
    ("PeerDownRISCV64Unique",),
    ("PeerDownRISCV64Bounds",),
    ("PeerDownRISCV64Determined",),
    ("PeerDownRISCV64Verified",),
    ("PeerDownRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.PeerDown" then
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
    if len(prior) != 10426:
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
        filename = f"PeerDown{isa}Equal"
        prefix = f"Libp2p.PeerDown.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="peer-down-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
