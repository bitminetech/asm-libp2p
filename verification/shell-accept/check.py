#!/usr/bin/env python3
"""Check the pending socket acceptance Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/shell-accept")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64Linux", "ARM64MacOS", "ARM64Windows", "X86_64Linux", "X86_64MacOS", "X86_64Windows", "RISCV64")
PRIOR_EXPECTED = "be4bffb72a4b76438684ea035e518f53a9d6b253"
PRIOR_CANDIDATE = "72002a2b1c60105f2c53c2cf5fbf1eca5f4687c9"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "IdxAddARM64Steps", "IdxFindLayout", "IdxFindReference",
     "IdxFindX86_64Steps", "KeepOutboundRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference",
     "PeerEvictX86_64Steps", "PeerReleaseReference", "QEventRISCV64Decode",
     "QEventRISCV64Interleavings", "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings",
     "RISCV64FFlags", "ShellAcceptOneARM64MacOSSteps", "ShellAcceptOneARM64WindowsSteps",
     "ShellAcceptOneX86_64MacOSEffect", "ShellAcceptOneX86_64WindowsEffect",
     "ShellConnEventReference", "ShellFcntlARM64Steps", "ShellFcntlX86_64Effect",
     "ShellLayoutRISCV64Decode", "ShellLayoutRISCV64Interleavings", "ShellLayoutReference",
     "ShellNonblockARM64Steps", "ShellNonblockX86_64Effect", "ShellPrepareARM64Steps",
     "ShellPrepareX86_64Effect",),
    ("BehaviourPenaltyRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds", "IdxFindX86_64Locality",
     "IdxFindX86_64Segments", "KeepOutboundRISCV64Fetch", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenFindReference",
     "ShellAcceptOneARM64MacOSSegments", "ShellAcceptOneARM64WindowsSegments",
     "ShellAcceptOneX86_64MacOSSegments", "ShellAcceptOneX86_64WindowsSegments",
     "ShellFcntlARM64Segments", "ShellFcntlX86_64Segments", "ShellLayoutARM64Steps",
     "ShellLayoutRISCV64Fetch", "ShellLayoutRISCV64Steps", "ShellNonblockARM64Segments",
     "ShellNonblockX86_64Segments", "ShellPrepareARM64Segments", "ShellPrepareX86_64Segments",),
    ("BehaviourPenaltyRISCV64Retire", "IdxFindAccess", "IdxFindX86_64Loop", "IdxFindX86_64Schedule",
     "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "ShellLayoutRISCV64RAM",),
    ("IdxFindX86_64Bytes", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QStreamOfRISCV64Support", "SeenFindTransport",
     "ShellLayoutRISCV64Scalar",),
    ("IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary", "PeerReleaseARM64Loop",
     "ShellLayoutRISCV64Boundary",),
    ("IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "PeerReleaseARM64Call",
     "ShellLayoutRISCV64Locality",),
    ("IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "PeerReleaseARM64Equal",
     "ShellLayoutRISCV64Path",),
    ("KeepOutboundRISCV64Access", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",
     "ShellLayoutRISCV64Equal",),
    ("KeepOutboundRISCV64Memory", "ShellFcntlARM64Memory", "ShellFcntlX86_64Memory",
     "ShellNonblockARM64Memory", "ShellNonblockX86_64Send",),
    ("KeepOutboundRISCV64BranchOps", "ShellFcntlARM64Send", "ShellFcntlX86_64Send",
     "ShellNonblockARM64Send", "ShellNonblockX86_64Receive",),
    ("ShellFcntlARM64Receive", "ShellFcntlX86_64Receive", "ShellNonblockARM64Receive",
     "ShellNonblockX86_64Equal",),
    ("ShellAcceptOneX86_64WindowsMemory", "ShellFcntlARM64Equal", "ShellFcntlX86_64Equal",
     "ShellNonblockARM64Equal",),
    ("ShellAcceptOneARM64WindowsMemory", "ShellAcceptOneX86_64WindowsEntry",
     "ShellPrepareARM64Memory", "ShellPrepareX86_64Memory",),
    ("ShellAcceptOneARM64WindowsEntry", "ShellAcceptOneX86_64WindowsNative", "ShellPrepareARM64Entry",
     "ShellPrepareX86_64Entry",),
    ("ShellAcceptOneARM64WindowsNative", "ShellAcceptOneX86_64WindowsLaunch",
     "ShellPrepareARM64Control", "ShellPrepareX86_64Control",),
    ("ShellAcceptOneARM64WindowsLaunch", "ShellAcceptOneX86_64WindowsOpen", "ShellPrepareARM64First",
     "ShellPrepareX86_64First",),
    ("ShellAcceptOneARM64WindowsOpen", "ShellAcceptOneX86_64WindowsRoute", "ShellPrepareARM64Second",
     "ShellPrepareX86_64Second",),
    ("ShellAcceptOneARM64WindowsRoute", "ShellAcceptOneX86_64WindowsCapture",
     "ShellPrepareARM64Option", "ShellPrepareX86_64Option",),
    ("ShellAcceptOneARM64WindowsCapture", "ShellAcceptOneX86_64WindowsExit", "ShellPrepareARM64Exit",
     "ShellPrepareX86_64Exit",),
    ("ShellAcceptOneARM64WindowsExit", "ShellAcceptOneX86_64WindowsDone", "ShellPrepareARM64Failure",
     "ShellPrepareX86_64Failure",),
    ("ShellAcceptOneARM64WindowsDone", "ShellAcceptOneX86_64WindowsConfigure",
     "ShellPrepareARM64Store", "ShellPrepareX86_64Store",),
    ("ShellAcceptOneARM64WindowsConfigure", "ShellAcceptOneX86_64WindowsEqual",
     "ShellPrepareARM64Equal", "ShellPrepareX86_64Equal",),
    ("ShellAcceptOneARM64MacOSChild", "ShellAcceptOneARM64MacOSMemory",
     "ShellAcceptOneARM64WindowsEqual", "ShellAcceptOneX86_64MacOSChild",
     "ShellAcceptOneX86_64MacOSMemory",),
    ("ShellAcceptOneARM64MacOSEntry", "ShellAcceptOneX86_64MacOSEntry",),
    ("ShellAcceptOneARM64MacOSNative", "ShellAcceptOneX86_64MacOSNative",),
    ("ShellAcceptOneARM64MacOSLaunch", "ShellAcceptOneX86_64MacOSLaunch",),
    ("ShellAcceptOneARM64MacOSOpen", "ShellAcceptOneX86_64MacOSOpen",),
    ("ShellAcceptOneARM64MacOSRoute", "ShellAcceptOneX86_64MacOSRoute",),
    ("ShellAcceptOneARM64MacOSCapture", "ShellAcceptOneX86_64MacOSCapture",),
    ("ShellAcceptOneARM64MacOSExit", "ShellAcceptOneX86_64MacOSExit",),
    ("ShellAcceptOneARM64MacOSDone", "ShellAcceptOneX86_64MacOSDone",),
    ("ShellAcceptOneARM64MacOSConfigure", "ShellAcceptOneX86_64MacOSConfigure",),
    ("ShellAcceptOneARM64MacOSEqual", "ShellAcceptOneX86_64MacOSEqual",),
)
EXPECTED = (
    ("Models/MuxRstRISCV64", "Models/QStreamOfRISCV64", "Models/RISCV64FFlags",
     "Models/ShellAcceptPendingRISCV64", "Proofs/ShellAddressRISCV64Validate",
     "Proofs/ShellAddressX86_64Validate", "Proofs/ShellSockaddrARM64Memory",
     "Proofs/ShellSockaddrRISCV64Prepare", "Reference/Hash", "Reference/IdxAdd",
     "Reference/KeepOutbound", "Reference/McArgs", "Reference/PeerRelease", "Reference/QStreamBind",
     "Reference/SeenArgs", "Reference/ShellConnEvent", "Reference/ShellFcntl",
     "Reference/ShellLayout", "Reference/ShellNonblock", "Reference/ShellWsaEnd",
     "Requirements/ShellAddressARM64Equal", "Requirements/ShellAddressRISCV64Equal",
     "Requirements/ShellAddressX86_64Equal",),
    ("Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/MuxRstRISCV64RAM",
     "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64", "Models/ShellFcntlARM64",
     "Models/ShellFcntlX86_64", "Models/ShellLayoutRISCV64Call", "Models/ShellNonblockARM64",
     "Models/ShellNonblockX86_64", "Models/ShellWsaEndARM64", "Models/ShellWsaEndX86_64",
     "Proofs/ShellAddressARM64Path", "Proofs/ShellAddressRISCV64Fields",
     "Proofs/ShellAddressX86_64Finish", "Reference/IdxFind", "Reference/PeerEvict",
     "Reference/QStreamOf", "Reference/ShellPrepare",),
    ("Models/IdxAddARM64Contract", "Models/IdxFindX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/ShellLayoutRISCV64Schedule",
     "Models/ShellPrepareARM64", "Models/ShellPrepareX86_64", "Proofs/ShellAddressARM64Validate",
     "Proofs/ShellAddressRISCV64IPv6", "Proofs/ShellAddressX86_64Body", "Reference/SeenFind",
     "Reference/ShellAcceptOne", "Requirements/KeepOutboundRISCV64", "Requirements/QStreamOfRISCV64",),
    ("Models/IdxFindX86_64Contract", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/QStreamOfRISCV64Schedule", "Models/ShellAcceptOneARM64MacOS",
     "Models/ShellAcceptOneARM64Windows", "Models/ShellAcceptOneX86_64MacOS",
     "Models/ShellAcceptOneX86_64Windows", "Models/ShellFcntlX86_64Contract",
     "Models/ShellNonblockX86_64Contract", "Models/ShellWsaEndX86_64Contract",
     "Proofs/ShellAddressARM64Finish", "Proofs/ShellAddressARM64IPv4",
     "Proofs/ShellAddressRISCV64Finish", "Proofs/ShellAddressX86_64Execution",
     "Reference/ShellAcceptPending", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal", "Requirements/ShellLayoutRISCV64Equal",),
    ("Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/ShellAcceptOneARM64MacOSRun", "Models/ShellAcceptOneARM64WindowsRun",
     "Models/ShellAcceptOneX86_64MacOSContract", "Models/ShellAcceptOneX86_64WindowsContract",
     "Models/ShellAcceptPendingARM64Linux", "Models/ShellAcceptPendingARM64MacOS",
     "Models/ShellAcceptPendingARM64Windows", "Models/ShellAcceptPendingPlan",
     "Models/ShellAcceptPendingX86_64Linux", "Models/ShellAcceptPendingX86_64MacOS",
     "Models/ShellAcceptPendingX86_64Windows", "Models/ShellFcntlARM64Run",
     "Models/ShellNonblockARM64Run", "Models/ShellPrepareARM64Run",
     "Models/ShellPrepareX86_64Contract", "Models/ShellWsaEndARM64Run",
     "Proofs/ShellAddressARM64IPv6", "Proofs/ShellAddressRISCV64Execution",
     "Proofs/ShellAddressX86_64Concurrency", "Requirements/IdxFindX86_64Equal",
     "Requirements/ShellFcntlX86_64Equal", "Requirements/ShellNonblockX86_64Equal",),
    ("Models/ShellAcceptOneX86_64MacOSBoundary", "Models/ShellAcceptOneX86_64WindowsBoundary",
     "Models/ShellAcceptPendingARM64LinuxRun", "Models/ShellAcceptPendingARM64MacOSRun",
     "Models/ShellAcceptPendingARM64WindowsRun", "Models/ShellAcceptPendingRISCV64Contract",
     "Models/ShellAcceptPendingX86_64LinuxContract", "Models/ShellAcceptPendingX86_64MacOSContract",
     "Models/ShellAcceptPendingX86_64WindowsContract", "Models/ShellFcntlARM64Contract",
     "Models/ShellNonblockARM64Contract", "Models/ShellPrepareX86_64Trace",
     "Models/ShellWsaEndARM64Contract", "Proofs/ShellAddressARM64Execution",
     "Proofs/ShellAddressRISCV64Equal", "Proofs/ShellAddressX86_64Equal",),
    ("Models/ShellAcceptOneARM64WindowsBoundary", "Models/ShellAcceptOneX86_64MacOSTrace",
     "Models/ShellAcceptOneX86_64WindowsTrace", "Models/ShellAcceptPendingARM64LinuxBoundary",
     "Models/ShellAcceptPendingARM64MacOSBoundary", "Models/ShellAcceptPendingARM64WindowsBoundary",
     "Models/ShellAcceptPendingRISCV64Schedule", "Models/ShellAcceptPendingX86_64LinuxBoundary",
     "Models/ShellAcceptPendingX86_64MacOSBoundary", "Models/ShellAcceptPendingX86_64WindowsBoundary",
     "Models/ShellPrepareARM64Contract", "Proofs/ShellAddressARM64Locality",
     "Requirements/ShellFcntlARM64Equal", "Requirements/ShellNonblockARM64Equal",
     "Requirements/ShellPrepareX86_64Equal",),
    ("Models/ShellAcceptOneARM64MacOSBoundary", "Models/ShellAcceptOneARM64WindowsTrace",
     "Models/ShellAcceptPendingARM64LinuxTrace", "Models/ShellAcceptPendingARM64MacOSTrace",
     "Models/ShellAcceptPendingARM64WindowsTrace", "Models/ShellAcceptPendingRISCV64Dispatch",
     "Models/ShellAcceptPendingX86_64LinuxTrace", "Models/ShellAcceptPendingX86_64MacOSTrace",
     "Models/ShellAcceptPendingX86_64WindowsTrace", "Models/ShellPrepareARM64Trace",
     "Proofs/ShellAddressARM64Concurrency", "Requirements/ShellAcceptOneX86_64MacOSEqual",
     "Requirements/ShellAcceptOneX86_64WindowsEqual",),
    ("Models/ShellAcceptOneARM64MacOSTrace", "Models/ShellAcceptPendingARM64LinuxSearch",
     "Models/ShellAcceptPendingARM64MacOSSearch", "Models/ShellAcceptPendingARM64WindowsSearch",
     "Models/ShellAcceptPendingRISCV64Native", "Models/ShellAcceptPendingX86_64LinuxSearch",
     "Models/ShellAcceptPendingX86_64MacOSSearch", "Models/ShellAcceptPendingX86_64WindowsSearch",
     "Proofs/ShellAddressARM64Equal", "Requirements/ShellAcceptOneARM64WindowsEqual",
     "Requirements/ShellPrepareARM64Equal",),
    ("Models/ShellAcceptPendingARM64LinuxNative", "Models/ShellAcceptPendingARM64MacOSNative",
     "Models/ShellAcceptPendingARM64WindowsNative", "Models/ShellAcceptPendingRISCV64Cycle",
     "Models/ShellAcceptPendingX86_64LinuxNative", "Models/ShellAcceptPendingX86_64MacOSNative",
     "Models/ShellAcceptPendingX86_64WindowsNative", "Requirements/ShellAcceptOneARM64MacOSEqual",),
    ("Models/ShellAcceptPendingARM64LinuxAccess", "Models/ShellAcceptPendingARM64MacOSAccess",
     "Models/ShellAcceptPendingARM64WindowsAccess", "Models/ShellAcceptPendingX86_64LinuxAccess",
     "Models/ShellAcceptPendingX86_64MacOSAccess", "Models/ShellAcceptPendingX86_64WindowsAccess",
     "Requirements/ShellAcceptPendingRISCV64Equal",),
    ("Models/ShellAcceptPendingARM64LinuxConverted", "Models/ShellAcceptPendingARM64LinuxService",
     "Models/ShellAcceptPendingARM64MacOSConverted", "Models/ShellAcceptPendingARM64MacOSService",
     "Models/ShellAcceptPendingARM64WindowsConverted", "Models/ShellAcceptPendingARM64WindowsService",
     "Models/ShellAcceptPendingX86_64LinuxConverted", "Models/ShellAcceptPendingX86_64LinuxService",
     "Models/ShellAcceptPendingX86_64MacOSConverted", "Models/ShellAcceptPendingX86_64MacOSService",
     "Models/ShellAcceptPendingX86_64WindowsConverted",
     "Models/ShellAcceptPendingX86_64WindowsService",),
    ("Models/ShellAcceptPendingARM64LinuxOption", "Models/ShellAcceptPendingARM64MacOSOption",
     "Models/ShellAcceptPendingARM64WindowsOption", "Models/ShellAcceptPendingX86_64LinuxOption",
     "Models/ShellAcceptPendingX86_64MacOSOption", "Models/ShellAcceptPendingX86_64WindowsOption",),
    ("Models/ShellAcceptPendingARM64LinuxDispatch", "Models/ShellAcceptPendingARM64MacOSDispatch",
     "Models/ShellAcceptPendingARM64WindowsDispatch", "Models/ShellAcceptPendingX86_64LinuxDispatch",
     "Models/ShellAcceptPendingX86_64MacOSDispatch", "Models/ShellAcceptPendingX86_64WindowsDispatch",),
    ("Requirements/ShellAcceptPendingARM64LinuxEqual",
     "Requirements/ShellAcceptPendingARM64MacOSEqual",
     "Requirements/ShellAcceptPendingARM64WindowsEqual",
     "Requirements/ShellAcceptPendingX86_64LinuxEqual",
     "Requirements/ShellAcceptPendingX86_64MacOSEqual",
     "Requirements/ShellAcceptPendingX86_64WindowsEqual",),
)
SUBMISSION = (
    ("ShellAcceptPendingARM64LinuxSteps", "ShellAcceptPendingARM64MacOSPreserve",
     "ShellAcceptPendingARM64MacOSSteps", "ShellAcceptPendingARM64WindowsPreserve",
     "ShellAcceptPendingARM64WindowsSteps", "ShellAcceptPendingPlan",
     "ShellAcceptPendingRISCV64Decode", "ShellAcceptPendingRISCV64Interleavings",
     "ShellAcceptPendingX86_64LinuxEffect", "ShellAcceptPendingX86_64MacOSEffect",
     "ShellAcceptPendingX86_64WindowsEffect",),
    ("ShellAcceptPendingARM64LinuxSegments", "ShellAcceptPendingARM64MacOSSegments",
     "ShellAcceptPendingARM64WindowsSegments", "ShellAcceptPendingRISCV64Fetch",
     "ShellAcceptPendingRISCV64Steps", "ShellAcceptPendingX86_64LinuxSegments",
     "ShellAcceptPendingX86_64MacOSSegments", "ShellAcceptPendingX86_64WindowsSegments",),
    ("ShellAcceptPendingARM64LinuxMemory", "ShellAcceptPendingARM64MacOSMemory",
     "ShellAcceptPendingARM64WindowsMemory", "ShellAcceptPendingRISCV64RAM",
     "ShellAcceptPendingX86_64LinuxMemory", "ShellAcceptPendingX86_64MacOSMemory",
     "ShellAcceptPendingX86_64WindowsMemory",),
    ("ShellAcceptPendingARM64LinuxSave", "ShellAcceptPendingARM64MacOSSave",
     "ShellAcceptPendingARM64WindowsSave", "ShellAcceptPendingRISCV64Boundary",
     "ShellAcceptPendingX86_64LinuxSave", "ShellAcceptPendingX86_64MacOSSave",
     "ShellAcceptPendingX86_64WindowsSave",),
    ("ShellAcceptPendingARM64LinuxLeave", "ShellAcceptPendingARM64MacOSLeave",
     "ShellAcceptPendingARM64WindowsLeave", "ShellAcceptPendingRISCV64Locality",
     "ShellAcceptPendingX86_64LinuxLeave", "ShellAcceptPendingX86_64MacOSLeave",
     "ShellAcceptPendingX86_64WindowsLeave",),
    ("ShellAcceptPendingARM64LinuxStart", "ShellAcceptPendingARM64MacOSStart",
     "ShellAcceptPendingARM64WindowsStart", "ShellAcceptPendingRISCV64Path",
     "ShellAcceptPendingX86_64LinuxStart", "ShellAcceptPendingX86_64MacOSStart",
     "ShellAcceptPendingX86_64WindowsStart",),
    ("ShellAcceptPendingARM64LinuxScan", "ShellAcceptPendingARM64MacOSScan",
     "ShellAcceptPendingARM64WindowsScan", "ShellAcceptPendingRISCV64Observations",
     "ShellAcceptPendingRISCV64Scalar", "ShellAcceptPendingX86_64LinuxScan",
     "ShellAcceptPendingX86_64MacOSScan", "ShellAcceptPendingX86_64WindowsScan",),
    ("ShellAcceptPendingARM64LinuxSearch", "ShellAcceptPendingARM64MacOSSearch",
     "ShellAcceptPendingARM64WindowsSearch", "ShellAcceptPendingRISCV64Branches",
     "ShellAcceptPendingRISCV64Ops", "ShellAcceptPendingRISCV64Store",
     "ShellAcceptPendingX86_64LinuxSearch", "ShellAcceptPendingX86_64MacOSSearch",
     "ShellAcceptPendingX86_64WindowsSearch",),
    ("ShellAcceptPendingARM64LinuxCalls", "ShellAcceptPendingARM64MacOSCalls",
     "ShellAcceptPendingARM64WindowsCalls", "ShellAcceptPendingRISCV64Return",
     "ShellAcceptPendingX86_64LinuxCalls", "ShellAcceptPendingX86_64MacOSCalls",
     "ShellAcceptPendingX86_64WindowsCalls",),
    ("ShellAcceptPendingARM64LinuxResult", "ShellAcceptPendingARM64MacOSResult",
     "ShellAcceptPendingARM64WindowsResult", "ShellAcceptPendingRISCV64Control",
     "ShellAcceptPendingX86_64LinuxResult", "ShellAcceptPendingX86_64MacOSResult",
     "ShellAcceptPendingX86_64WindowsResult",),
    ("ShellAcceptPendingARM64LinuxWorkspace", "ShellAcceptPendingARM64MacOSWorkspace",
     "ShellAcceptPendingARM64WindowsWorkspace", "ShellAcceptPendingRISCV64Memory",
     "ShellAcceptPendingX86_64LinuxWorkspace", "ShellAcceptPendingX86_64MacOSWorkspace",
     "ShellAcceptPendingX86_64WindowsWorkspace",),
    ("ShellAcceptPendingARM64LinuxWrites", "ShellAcceptPendingARM64MacOSWrites",
     "ShellAcceptPendingARM64WindowsWrites", "ShellAcceptPendingRISCV64Accept",
     "ShellAcceptPendingRISCV64Address", "ShellAcceptPendingRISCV64Advance",
     "ShellAcceptPendingRISCV64Clear", "ShellAcceptPendingRISCV64Enter",
     "ShellAcceptPendingRISCV64Flags", "ShellAcceptPendingRISCV64Full",
     "ShellAcceptPendingRISCV64Init", "ShellAcceptPendingRISCV64Leave",
     "ShellAcceptPendingRISCV64Listener", "ShellAcceptPendingRISCV64Ok",
     "ShellAcceptPendingRISCV64Option", "ShellAcceptPendingRISCV64Publish",
     "ShellAcceptPendingRISCV64Record", "ShellAcceptPendingRISCV64Room",
     "ShellAcceptPendingRISCV64Test", "ShellAcceptPendingX86_64LinuxWrites",
     "ShellAcceptPendingX86_64MacOSWrites", "ShellAcceptPendingX86_64WindowsWrites",),
    ("ShellAcceptPendingARM64LinuxAddress", "ShellAcceptPendingARM64MacOSAddress",
     "ShellAcceptPendingARM64WindowsAddress", "ShellAcceptPendingRISCV64Frame",
     "ShellAcceptPendingX86_64LinuxAddress", "ShellAcceptPendingX86_64MacOSAddress",
     "ShellAcceptPendingX86_64WindowsAddress",),
    ("ShellAcceptPendingARM64LinuxBridge", "ShellAcceptPendingARM64MacOSBridge",
     "ShellAcceptPendingARM64WindowsBridge", "ShellAcceptPendingRISCV64Start",
     "ShellAcceptPendingX86_64LinuxBridge", "ShellAcceptPendingX86_64MacOSBridge",
     "ShellAcceptPendingX86_64WindowsBridge",),
    ("ShellAcceptPendingARM64LinuxConvert", "ShellAcceptPendingARM64MacOSConvert",
     "ShellAcceptPendingARM64WindowsConvert", "ShellAcceptPendingRISCV64Search",
     "ShellAcceptPendingX86_64LinuxConvert", "ShellAcceptPendingX86_64MacOSConvert",
     "ShellAcceptPendingX86_64WindowsConvert",),
    ("ShellAcceptPendingARM64LinuxArea", "ShellAcceptPendingARM64MacOSArea",
     "ShellAcceptPendingARM64WindowsArea", "ShellAcceptPendingRISCV64Launch",
     "ShellAcceptPendingX86_64LinuxArea", "ShellAcceptPendingX86_64MacOSArea",
     "ShellAcceptPendingX86_64WindowsArea",),
    ("ShellAcceptPendingARM64LinuxReady", "ShellAcceptPendingARM64MacOSReady",
     "ShellAcceptPendingARM64WindowsReady", "ShellAcceptPendingRISCV64Held",
     "ShellAcceptPendingX86_64LinuxReady", "ShellAcceptPendingX86_64MacOSReady",
     "ShellAcceptPendingX86_64WindowsReady",),
    ("ShellAcceptPendingARM64LinuxOpen", "ShellAcceptPendingARM64MacOSOpen",
     "ShellAcceptPendingARM64WindowsOpen", "ShellAcceptPendingRISCV64Bridge",
     "ShellAcceptPendingRISCV64Prepare", "ShellAcceptPendingX86_64LinuxOpen",
     "ShellAcceptPendingX86_64MacOSOpen", "ShellAcceptPendingX86_64WindowsOpen",),
    ("ShellAcceptPendingARM64LinuxOption", "ShellAcceptPendingARM64MacOSOption",
     "ShellAcceptPendingARM64WindowsOption", "ShellAcceptPendingRISCV64Source",
     "ShellAcceptPendingX86_64LinuxOption", "ShellAcceptPendingX86_64MacOSOption",
     "ShellAcceptPendingX86_64WindowsOption",),
    ("ShellAcceptPendingARM64LinuxReport", "ShellAcceptPendingARM64MacOSReport",
     "ShellAcceptPendingARM64WindowsReport", "ShellAcceptPendingRISCV64Convert",
     "ShellAcceptPendingX86_64LinuxReport", "ShellAcceptPendingX86_64MacOSReport",
     "ShellAcceptPendingX86_64WindowsReport",),
    ("ShellAcceptPendingARM64LinuxDecision", "ShellAcceptPendingARM64MacOSDecision",
     "ShellAcceptPendingARM64WindowsDecision", "ShellAcceptPendingRISCV64Commit",
     "ShellAcceptPendingX86_64LinuxDecision", "ShellAcceptPendingX86_64MacOSDecision",
     "ShellAcceptPendingX86_64WindowsDecision",),
    ("ShellAcceptPendingARM64LinuxEqual", "ShellAcceptPendingARM64MacOSEqual",
     "ShellAcceptPendingARM64WindowsEqual", "ShellAcceptPendingRISCV64Run",
     "ShellAcceptPendingX86_64LinuxEqual", "ShellAcceptPendingX86_64MacOSEqual",
     "ShellAcceptPendingX86_64WindowsEqual",),
    ("ShellAcceptPendingRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ShellAcceptPending" then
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
    if len(prior) != 7869:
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
        filename = f"ShellAcceptPending{isa}Equal"
        platform = next((os for os in ("Linux", "MacOS", "Windows") if isa.endswith(os)), "")
        prefix = f"Libp2p.ShellAcceptPending.{isa.removesuffix(platform)}" + ("." + platform if platform else "")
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

    with ThreadPoolExecutor(max_workers=7) as workers:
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
    with tempfile.TemporaryDirectory(prefix="shell-accept-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
