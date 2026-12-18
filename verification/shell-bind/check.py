#!/usr/bin/env python3
"""Check the UDP socket binding Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/shell-bind")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64Linux", "ARM64MacOS", "ARM64Windows", "X86_64Linux", "X86_64MacOS", "X86_64Windows", "RISCV64")
PRIOR_EXPECTED = "02a6197ee634ec4921fbbffbd22c17c5c5628c4e"
PRIOR_CANDIDATE = "161cedaecd54bda49a052fcfbc6f89a0bb9bf008"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "IdxAddARM64Steps", "IdxFindLayout", "IdxFindReference",
     "IdxFindX86_64Steps", "KeepOutboundRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference",
     "PeerEvictX86_64Steps", "PeerReleaseReference", "QEventRISCV64Decode",
     "QEventRISCV64Interleavings", "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings",
     "RISCV64FFlags", "ShellConnEventReference", "ShellFcntlARM64Steps", "ShellFcntlX86_64Effect",
     "ShellLayoutRISCV64Decode", "ShellLayoutRISCV64Interleavings", "ShellLayoutReference",
     "ShellNoConnresetARM64Steps", "ShellNoConnresetX86_64Effect", "ShellNonblockARM64Steps",
     "ShellNonblockX86_64Effect", "ShellPrepareARM64Steps", "ShellPrepareX86_64Effect",
     "ShellUdpReadRISCV64Decode", "ShellUdpReadRISCV64Interleavings", "ShellUdpSocketARM64MacOSSteps",
     "ShellUdpSocketARM64WindowsSteps", "ShellUdpSocketX86_64MacOSEffect",
     "ShellUdpSocketX86_64WindowsEffect",),
    ("BehaviourPenaltyRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds", "IdxFindX86_64Locality",
     "IdxFindX86_64Segments", "KeepOutboundRISCV64Fetch", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenFindReference",
     "ShellFcntlARM64Segments", "ShellFcntlX86_64Segments", "ShellLayoutARM64Steps",
     "ShellLayoutRISCV64Fetch", "ShellLayoutRISCV64Steps", "ShellNoConnresetARM64Segments",
     "ShellNoConnresetX86_64Segments", "ShellNonblockARM64Segments", "ShellNonblockX86_64Segments",
     "ShellPrepareARM64Segments", "ShellPrepareX86_64Segments", "ShellUdpReadRISCV64Fetch",
     "ShellUdpReadRISCV64Steps", "ShellUdpSocketARM64MacOSSegments",
     "ShellUdpSocketARM64WindowsSegments", "ShellUdpSocketX86_64MacOSSegments",
     "ShellUdpSocketX86_64WindowsSegments",),
    ("BehaviourPenaltyRISCV64Retire", "IdxFindAccess", "IdxFindX86_64Loop", "IdxFindX86_64Schedule",
     "PeerReleaseARM64Steps", "QEventRISCV64Boundary", "QEventRISCV64Steps",
     "QStreamOfRISCV64Boundary", "QStreamOfRISCV64Steps", "ShellLayoutRISCV64RAM",
     "ShellUdpReadRISCV64RAM",),
    ("IdxFindX86_64Bytes", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QStreamOfRISCV64Support", "SeenFindTransport",
     "ShellLayoutRISCV64Scalar", "ShellUdpReadRISCV64Boundary",),
    ("IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary", "PeerReleaseARM64Loop",
     "ShellLayoutRISCV64Boundary", "ShellUdpReadRISCV64Locality",),
    ("IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "PeerReleaseARM64Call",
     "ShellLayoutRISCV64Locality", "ShellUdpReadRISCV64Path",),
    ("IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "PeerReleaseARM64Equal",
     "ShellLayoutRISCV64Path", "ShellUdpReadRISCV64Observations", "ShellUdpReadRISCV64Scalar",),
    ("KeepOutboundRISCV64Access", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",
     "ShellLayoutRISCV64Equal", "ShellUdpReadRISCV64Ops",),
    ("KeepOutboundRISCV64Memory", "ShellFcntlARM64Memory", "ShellFcntlX86_64Memory",
     "ShellNoConnresetARM64Memory", "ShellNoConnresetX86_64Memory", "ShellNonblockARM64Memory",
     "ShellNonblockX86_64Send",),
    ("KeepOutboundRISCV64BranchOps", "ShellFcntlARM64Send", "ShellFcntlX86_64Send",
     "ShellNoConnresetARM64Send", "ShellNoConnresetX86_64Send", "ShellNonblockARM64Send",
     "ShellNonblockX86_64Receive",),
    ("ShellFcntlARM64Receive", "ShellFcntlX86_64Receive", "ShellNoConnresetARM64Receive",
     "ShellNoConnresetX86_64Receive", "ShellNonblockARM64Receive", "ShellNonblockX86_64Equal",),
    ("ShellFcntlARM64Equal", "ShellFcntlX86_64Equal", "ShellNoConnresetARM64Equal",
     "ShellNoConnresetX86_64Equal", "ShellNonblockARM64Equal",),
    ("ShellPrepareARM64Memory", "ShellPrepareX86_64Memory", "ShellUdpSocketARM64WindowsMemory",
     "ShellUdpSocketX86_64WindowsMemory",),
    ("ShellPrepareARM64Entry", "ShellPrepareX86_64Entry", "ShellUdpSocketARM64WindowsEntry",
     "ShellUdpSocketX86_64WindowsEntry",),
    ("ShellPrepareARM64Control", "ShellPrepareX86_64Control", "ShellUdpSocketARM64WindowsNative",
     "ShellUdpSocketX86_64WindowsNative",),
    ("ShellPrepareARM64First", "ShellPrepareX86_64First", "ShellUdpSocketARM64WindowsLaunch",
     "ShellUdpSocketX86_64WindowsLaunch",),
    ("ShellPrepareARM64Second", "ShellPrepareX86_64Second", "ShellUdpSocketARM64WindowsOpen",
     "ShellUdpSocketX86_64WindowsOpen",),
    ("ShellPrepareARM64Option", "ShellPrepareX86_64Option", "ShellUdpSocketARM64WindowsRoute",
     "ShellUdpSocketX86_64WindowsRoute",),
    ("ShellPrepareARM64Exit", "ShellPrepareX86_64Exit", "ShellUdpSocketARM64WindowsCapture",
     "ShellUdpSocketX86_64WindowsCapture",),
    ("ShellPrepareARM64Failure", "ShellPrepareX86_64Failure", "ShellUdpSocketARM64WindowsExit",
     "ShellUdpSocketX86_64WindowsExit",),
    ("ShellPrepareARM64Store", "ShellPrepareX86_64Store", "ShellUdpSocketARM64WindowsDone",
     "ShellUdpSocketX86_64WindowsDone",),
    ("ShellPrepareARM64Equal", "ShellPrepareX86_64Equal", "ShellUdpSocketARM64WindowsConfigure",
     "ShellUdpSocketX86_64WindowsConfigure",),
    ("ShellUdpSocketARM64MacOSChild", "ShellUdpSocketARM64MacOSMemory",
     "ShellUdpSocketARM64WindowsEqual", "ShellUdpSocketX86_64MacOSChild",
     "ShellUdpSocketX86_64MacOSMemory", "ShellUdpSocketX86_64WindowsEqual",),
    ("ShellUdpSocketARM64MacOSEntry", "ShellUdpSocketX86_64MacOSEntry",),
    ("ShellUdpSocketARM64MacOSNative", "ShellUdpSocketX86_64MacOSNative",),
    ("ShellUdpSocketARM64MacOSLaunch", "ShellUdpSocketX86_64MacOSLaunch",),
    ("ShellUdpSocketARM64MacOSOpen", "ShellUdpSocketX86_64MacOSOpen",),
    ("ShellUdpSocketARM64MacOSRoute", "ShellUdpSocketX86_64MacOSRoute",),
    ("ShellUdpSocketARM64MacOSCapture", "ShellUdpSocketX86_64MacOSCapture",),
    ("ShellUdpSocketARM64MacOSExit", "ShellUdpSocketX86_64MacOSExit",),
    ("ShellUdpSocketARM64MacOSDone", "ShellUdpSocketX86_64MacOSDone",),
    ("ShellUdpSocketARM64MacOSConfigure", "ShellUdpSocketX86_64MacOSConfigure",),
    ("ShellUdpSocketARM64MacOSEqual", "ShellUdpSocketX86_64MacOSEqual",),
)
EXPECTED = (
    ("Models/MuxRstRISCV64", "Models/QStreamOfRISCV64", "Models/RISCV64FFlags",
     "Models/ShellBindRISCV64", "Models/ShellUdpReadRISCV64", "Proofs/ShellAddressRISCV64Validate",
     "Proofs/ShellAddressX86_64Validate", "Proofs/ShellSockaddrARM64Memory",
     "Proofs/ShellSockaddrRISCV64Prepare", "Proofs/ShellSockaddrX86_64Path", "Reference/Hash",
     "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs", "Reference/PeerRelease",
     "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellConnEvent",
     "Reference/ShellFcntl", "Reference/ShellLayout", "Reference/ShellNoConnreset",
     "Reference/ShellNonblock", "Reference/ShellUdpRead", "Reference/ShellWsaEnd",
     "Requirements/ShellAddressARM64Equal", "Requirements/ShellAddressRISCV64Equal",
     "Requirements/ShellAddressX86_64Equal", "Requirements/ShellSockaddrARM64Equal",
     "Requirements/ShellSockaddrRISCV64Equal", "Requirements/ShellSockaddrX86_64Equal",),
    ("Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/MuxRstRISCV64RAM",
     "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64", "Models/ShellFcntlARM64",
     "Models/ShellFcntlX86_64", "Models/ShellLayoutRISCV64Call", "Models/ShellNoConnresetARM64",
     "Models/ShellNoConnresetX86_64", "Models/ShellNonblockARM64", "Models/ShellNonblockX86_64",
     "Models/ShellUdpReadPlan", "Models/ShellWsaEndARM64", "Models/ShellWsaEndX86_64",
     "Proofs/ShellAddressARM64Path", "Proofs/ShellAddressRISCV64Fields",
     "Proofs/ShellAddressX86_64Finish", "Proofs/ShellSockaddrARM64Path",
     "Proofs/ShellSockaddrRISCV64Select", "Proofs/ShellSockaddrX86_64Operands", "Reference/IdxFind",
     "Reference/PeerEvict", "Reference/QStreamOf", "Reference/ShellPrepare",),
    ("Models/IdxAddARM64Contract", "Models/IdxFindX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/ShellLayoutRISCV64Schedule",
     "Models/ShellPrepareARM64", "Models/ShellPrepareX86_64", "Models/ShellUdpReadRISCV64Contract",
     "Proofs/ShellAddressARM64Validate", "Proofs/ShellAddressRISCV64IPv6",
     "Proofs/ShellAddressX86_64Body", "Proofs/ShellSockaddrARM64Execution",
     "Proofs/ShellSockaddrRISCV64Result", "Proofs/ShellSockaddrX86_64Prepare", "Reference/SeenFind",
     "Reference/ShellUdpSocket", "Requirements/KeepOutboundRISCV64", "Requirements/QStreamOfRISCV64",),
    ("Models/IdxFindX86_64Contract", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/QStreamOfRISCV64Schedule", "Models/ShellFcntlX86_64Contract",
     "Models/ShellNoConnresetX86_64Contract", "Models/ShellNonblockX86_64Contract",
     "Models/ShellUdpReadRISCV64Schedule", "Models/ShellUdpSocketARM64MacOS",
     "Models/ShellUdpSocketARM64Windows", "Models/ShellUdpSocketX86_64MacOS",
     "Models/ShellUdpSocketX86_64Windows", "Models/ShellWsaEndX86_64Contract",
     "Proofs/ShellAddressARM64Finish", "Proofs/ShellAddressARM64IPv4",
     "Proofs/ShellAddressRISCV64Finish", "Proofs/ShellAddressX86_64Execution",
     "Proofs/ShellSockaddrARM64Result", "Proofs/ShellSockaddrRISCV64Finish",
     "Proofs/ShellSockaddrX86_64Result", "Reference/ShellBind", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal", "Requirements/ShellLayoutRISCV64Equal",),
    ("Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract", "Models/ShellBindARM64Linux",
     "Models/ShellBindARM64MacOS", "Models/ShellBindARM64Windows", "Models/ShellBindContract",
     "Models/ShellBindX86_64Linux", "Models/ShellBindX86_64MacOS", "Models/ShellBindX86_64Windows",
     "Models/ShellFcntlARM64Run", "Models/ShellNoConnresetARM64Run", "Models/ShellNonblockARM64Run",
     "Models/ShellPrepareARM64Run", "Models/ShellPrepareX86_64Contract",
     "Models/ShellUdpSocketARM64MacOSRun", "Models/ShellUdpSocketARM64WindowsRun",
     "Models/ShellUdpSocketX86_64MacOSContract", "Models/ShellUdpSocketX86_64WindowsContract",
     "Models/ShellWsaEndARM64Run", "Proofs/ShellAddressARM64IPv6",
     "Proofs/ShellAddressRISCV64Execution", "Proofs/ShellAddressX86_64Concurrency",
     "Proofs/ShellSockaddrARM64Locality", "Proofs/ShellSockaddrRISCV64Equal",
     "Proofs/ShellSockaddrX86_64Concurrency", "Requirements/IdxFindX86_64Equal",
     "Requirements/ShellFcntlX86_64Equal", "Requirements/ShellNoConnresetX86_64Equal",
     "Requirements/ShellNonblockX86_64Equal",),
    ("Models/ShellBindARM64LinuxRun", "Models/ShellBindARM64MacOSRun",
     "Models/ShellBindARM64WindowsRun", "Models/ShellBindRISCV64Contract",
     "Models/ShellBindX86_64LinuxContract", "Models/ShellBindX86_64MacOSContract",
     "Models/ShellBindX86_64WindowsContract", "Models/ShellFcntlARM64Contract",
     "Models/ShellNoConnresetARM64Contract", "Models/ShellNonblockARM64Contract",
     "Models/ShellPrepareX86_64Trace", "Models/ShellUdpSocketX86_64MacOSBoundary",
     "Models/ShellUdpSocketX86_64WindowsBoundary", "Models/ShellWsaEndARM64Contract",
     "Proofs/ShellAddressARM64Execution", "Proofs/ShellAddressRISCV64Equal",
     "Proofs/ShellAddressX86_64Equal", "Proofs/ShellSockaddrARM64Concurrency",
     "Proofs/ShellSockaddrX86_64Equal",),
    ("Models/ShellBindARM64LinuxBoundary", "Models/ShellBindARM64MacOSBoundary",
     "Models/ShellBindARM64WindowsBoundary", "Models/ShellBindRISCV64Schedule",
     "Models/ShellBindX86_64LinuxBoundary", "Models/ShellBindX86_64MacOSBoundary",
     "Models/ShellBindX86_64WindowsBoundary", "Models/ShellPrepareARM64Contract",
     "Models/ShellUdpSocketARM64WindowsBoundary", "Models/ShellUdpSocketX86_64MacOSTrace",
     "Models/ShellUdpSocketX86_64WindowsTrace", "Proofs/ShellAddressARM64Locality",
     "Proofs/ShellSockaddrARM64Equal", "Requirements/ShellFcntlARM64Equal",
     "Requirements/ShellNoConnresetARM64Equal", "Requirements/ShellNonblockARM64Equal",
     "Requirements/ShellPrepareX86_64Equal",),
    ("Models/ShellBindARM64LinuxTrace", "Models/ShellBindARM64MacOSTrace",
     "Models/ShellBindARM64WindowsTrace", "Models/ShellBindRISCV64Dispatch",
     "Models/ShellBindX86_64LinuxTrace", "Models/ShellBindX86_64MacOSTrace",
     "Models/ShellBindX86_64WindowsTrace", "Models/ShellPrepareARM64Trace",
     "Models/ShellUdpSocketARM64MacOSBoundary", "Models/ShellUdpSocketARM64WindowsTrace",
     "Proofs/ShellAddressARM64Concurrency", "Requirements/ShellUdpSocketX86_64MacOSEqual",
     "Requirements/ShellUdpSocketX86_64WindowsEqual",),
    ("Models/ShellBindARM64LinuxNative", "Models/ShellBindARM64MacOSNative",
     "Models/ShellBindARM64WindowsNative", "Models/ShellBindRISCV64Native",
     "Models/ShellBindX86_64LinuxNative", "Models/ShellBindX86_64MacOSNative",
     "Models/ShellBindX86_64WindowsNative", "Models/ShellUdpSocketARM64MacOSTrace",
     "Proofs/ShellAddressARM64Equal", "Requirements/ShellPrepareARM64Equal",
     "Requirements/ShellUdpSocketARM64WindowsEqual",),
    ("Models/ShellBindARM64LinuxAccess", "Models/ShellBindARM64MacOSAccess",
     "Models/ShellBindARM64WindowsAccess", "Models/ShellBindRISCV64Cycle",
     "Models/ShellBindX86_64LinuxAccess", "Models/ShellBindX86_64MacOSAccess",
     "Models/ShellBindX86_64WindowsAccess", "Requirements/ShellUdpSocketARM64MacOSEqual",),
    ("Models/ShellBindARM64LinuxConverted", "Models/ShellBindARM64LinuxEncoded",
     "Models/ShellBindARM64LinuxService", "Models/ShellBindARM64MacOSConverted",
     "Models/ShellBindARM64MacOSEncoded", "Models/ShellBindARM64MacOSService",
     "Models/ShellBindARM64WindowsConverted", "Models/ShellBindARM64WindowsEncoded",
     "Models/ShellBindARM64WindowsService", "Models/ShellBindRISCV64Network",
     "Models/ShellBindX86_64LinuxConverted", "Models/ShellBindX86_64LinuxEncoded",
     "Models/ShellBindX86_64LinuxService", "Models/ShellBindX86_64MacOSConverted",
     "Models/ShellBindX86_64MacOSEncoded", "Models/ShellBindX86_64MacOSService",
     "Models/ShellBindX86_64WindowsConverted", "Models/ShellBindX86_64WindowsEncoded",
     "Models/ShellBindX86_64WindowsService",),
    ("Models/ShellBindARM64LinuxNetwork", "Models/ShellBindARM64MacOSNetwork",
     "Models/ShellBindARM64WindowsNetwork", "Models/ShellBindRISCV64Report",
     "Models/ShellBindX86_64LinuxNetwork", "Models/ShellBindX86_64MacOSNetwork",
     "Models/ShellBindX86_64WindowsNetwork",),
    ("Models/ShellBindARM64LinuxDispatch", "Models/ShellBindARM64MacOSDispatch",
     "Models/ShellBindARM64WindowsDispatch", "Models/ShellBindX86_64LinuxDispatch",
     "Models/ShellBindX86_64MacOSDispatch", "Models/ShellBindX86_64WindowsDispatch",
     "Requirements/ShellBindRISCV64Equal",),
    ("Requirements/ShellBindARM64LinuxEqual", "Requirements/ShellBindARM64MacOSEqual",
     "Requirements/ShellBindARM64WindowsEqual", "Requirements/ShellBindX86_64LinuxEqual",
     "Requirements/ShellBindX86_64MacOSEqual", "Requirements/ShellBindX86_64WindowsEqual",),
)
SUBMISSION = (
    ("ShellBindARM64LinuxSteps", "ShellBindARM64MacOSPreserve", "ShellBindARM64MacOSSteps",
     "ShellBindARM64WindowsPreserve", "ShellBindARM64WindowsSteps", "ShellBindContract",
     "ShellBindRISCV64Decode", "ShellBindRISCV64Interleavings", "ShellBindX86_64LinuxEffect",
     "ShellBindX86_64MacOSEffect", "ShellBindX86_64WindowsEffect",),
    ("ShellBindARM64LinuxSegments", "ShellBindARM64MacOSSegments", "ShellBindARM64WindowsSegments",
     "ShellBindRISCV64Fetch", "ShellBindRISCV64Steps", "ShellBindX86_64LinuxSegments",
     "ShellBindX86_64MacOSSegments", "ShellBindX86_64WindowsSegments",),
    ("ShellBindARM64LinuxMemory", "ShellBindARM64MacOSMemory", "ShellBindARM64WindowsMemory",
     "ShellBindRISCV64RAM", "ShellBindX86_64LinuxMemory", "ShellBindX86_64MacOSMemory",
     "ShellBindX86_64WindowsMemory",),
    ("ShellBindARM64LinuxSave", "ShellBindARM64MacOSSave", "ShellBindARM64WindowsSave",
     "ShellBindRISCV64Boundary", "ShellBindX86_64LinuxSave", "ShellBindX86_64MacOSSave",
     "ShellBindX86_64WindowsSave",),
    ("ShellBindARM64LinuxLeave", "ShellBindARM64MacOSLeave", "ShellBindARM64WindowsLeave",
     "ShellBindRISCV64Locality", "ShellBindX86_64LinuxLeave", "ShellBindX86_64MacOSLeave",
     "ShellBindX86_64WindowsLeave",),
    ("ShellBindARM64LinuxWorkspace", "ShellBindARM64MacOSWorkspace", "ShellBindARM64WindowsWorkspace",
     "ShellBindRISCV64Path", "ShellBindX86_64LinuxWorkspace", "ShellBindX86_64MacOSWorkspace",
     "ShellBindX86_64WindowsWorkspace",),
    ("ShellBindARM64LinuxClear", "ShellBindARM64LinuxStart", "ShellBindARM64MacOSClear",
     "ShellBindARM64MacOSStart", "ShellBindARM64WindowsClear", "ShellBindARM64WindowsStart",
     "ShellBindRISCV64Observations", "ShellBindRISCV64Scalar", "ShellBindX86_64LinuxClear",
     "ShellBindX86_64LinuxStart", "ShellBindX86_64MacOSClear", "ShellBindX86_64MacOSStart",
     "ShellBindX86_64WindowsClear", "ShellBindX86_64WindowsStart",),
    ("ShellBindARM64LinuxBranches", "ShellBindARM64MacOSBranches", "ShellBindARM64WindowsBranches",
     "ShellBindRISCV64Branches", "ShellBindRISCV64Ops", "ShellBindRISCV64Store",
     "ShellBindX86_64LinuxBranches", "ShellBindX86_64MacOSBranches", "ShellBindX86_64WindowsBranches",),
    ("ShellBindARM64LinuxBindArgs", "ShellBindARM64LinuxErrorArgs", "ShellBindARM64LinuxInstall",
     "ShellBindARM64LinuxOptionArgs", "ShellBindARM64LinuxResult", "ShellBindARM64LinuxSocketArgs",
     "ShellBindARM64MacOSBindArgs", "ShellBindARM64MacOSErrorArgs", "ShellBindARM64MacOSInstall",
     "ShellBindARM64MacOSOptionArgs", "ShellBindARM64MacOSResult", "ShellBindARM64MacOSSocketArgs",
     "ShellBindARM64WindowsBindArgs", "ShellBindARM64WindowsErrorArgs",
     "ShellBindARM64WindowsInstall", "ShellBindARM64WindowsOptionArgs", "ShellBindARM64WindowsResult",
     "ShellBindARM64WindowsSocketArgs", "ShellBindRISCV64Return", "ShellBindX86_64LinuxBindArgs",
     "ShellBindX86_64LinuxErrorArgs", "ShellBindX86_64LinuxInstall", "ShellBindX86_64LinuxOptionArgs",
     "ShellBindX86_64LinuxResult", "ShellBindX86_64LinuxSocketArgs", "ShellBindX86_64MacOSBindArgs",
     "ShellBindX86_64MacOSErrorArgs", "ShellBindX86_64MacOSInstall", "ShellBindX86_64MacOSOptionArgs",
     "ShellBindX86_64MacOSResult", "ShellBindX86_64MacOSSocketArgs", "ShellBindX86_64WindowsBindArgs",
     "ShellBindX86_64WindowsErrorArgs", "ShellBindX86_64WindowsInstall",
     "ShellBindX86_64WindowsOptionArgs", "ShellBindX86_64WindowsResult",
     "ShellBindX86_64WindowsSocketArgs",),
    ("ShellBindARM64LinuxBridge", "ShellBindARM64MacOSBridge", "ShellBindARM64WindowsBridge",
     "ShellBindRISCV64Control", "ShellBindX86_64LinuxBridge", "ShellBindX86_64MacOSBridge",
     "ShellBindX86_64WindowsBridge",),
    ("ShellBindARM64LinuxConvert", "ShellBindARM64LinuxEncode", "ShellBindARM64LinuxReady",
     "ShellBindARM64MacOSConvert", "ShellBindARM64MacOSEncode", "ShellBindARM64MacOSReady",
     "ShellBindARM64WindowsConvert", "ShellBindARM64WindowsEncode", "ShellBindARM64WindowsReady",
     "ShellBindRISCV64Memory", "ShellBindX86_64LinuxConvert", "ShellBindX86_64LinuxEncode",
     "ShellBindX86_64LinuxReady", "ShellBindX86_64MacOSConvert", "ShellBindX86_64MacOSEncode",
     "ShellBindX86_64MacOSReady", "ShellBindX86_64WindowsConvert", "ShellBindX86_64WindowsEncode",
     "ShellBindX86_64WindowsReady",),
    ("ShellBindARM64LinuxReply", "ShellBindARM64MacOSReply", "ShellBindARM64WindowsReply",
     "ShellBindRISCV64Address", "ShellBindRISCV64BindSocket", "ShellBindRISCV64Capacity",
     "ShellBindRISCV64Clear", "ShellBindRISCV64CloseSocket", "ShellBindRISCV64Enter",
     "ShellBindRISCV64Failure", "ShellBindRISCV64FamilyTest", "ShellBindRISCV64Install",
     "ShellBindRISCV64Ipv6", "ShellBindRISCV64KeepSocket", "ShellBindRISCV64Leave",
     "ShellBindRISCV64LocalName", "ShellBindRISCV64Ok", "ShellBindRISCV64OpenFailed",
     "ShellBindRISCV64OpenSocket", "ShellBindRISCV64RecvBuf", "ShellBindRISCV64SendBuf",
     "ShellBindRISCV64Sockaddr", "ShellBindRISCV64V6", "ShellBindRISCV64V6Test",
     "ShellBindX86_64LinuxReply", "ShellBindX86_64MacOSReply", "ShellBindX86_64WindowsReply",),
    ("ShellBindARM64LinuxInvoke", "ShellBindARM64MacOSInvoke", "ShellBindARM64WindowsInvoke",
     "ShellBindRISCV64Frame", "ShellBindX86_64LinuxInvoke", "ShellBindX86_64MacOSInvoke",
     "ShellBindX86_64WindowsInvoke",),
    ("ShellBindARM64LinuxReport", "ShellBindARM64MacOSReport", "ShellBindARM64WindowsReport",
     "ShellBindRISCV64Start", "ShellBindX86_64LinuxReport", "ShellBindX86_64MacOSReport",
     "ShellBindX86_64WindowsReport",),
    ("ShellBindARM64LinuxDecision", "ShellBindARM64MacOSDecision", "ShellBindARM64WindowsDecision",
     "ShellBindRISCV64Held", "ShellBindX86_64LinuxDecision", "ShellBindX86_64MacOSDecision",
     "ShellBindX86_64WindowsDecision",),
    ("ShellBindARM64LinuxRun", "ShellBindARM64MacOSRun", "ShellBindARM64WindowsRun",
     "ShellBindRISCV64Bridge", "ShellBindRISCV64Invoke", "ShellBindX86_64LinuxRun",
     "ShellBindX86_64MacOSRun", "ShellBindX86_64WindowsRun",),
    ("ShellBindARM64LinuxEqual", "ShellBindARM64MacOSEqual", "ShellBindARM64WindowsEqual",
     "ShellBindRISCV64Encode", "ShellBindRISCV64Finish", "ShellBindX86_64LinuxEqual",
     "ShellBindX86_64MacOSEqual", "ShellBindX86_64WindowsEqual",),
    ("ShellBindRISCV64Calls",),
    ("ShellBindRISCV64Routes",),
    ("ShellBindRISCV64Decision",),
    ("ShellBindRISCV64Run",),
    ("ShellBindRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ShellBind" then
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
    if len(prior) != 8048:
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
        filename = f"ShellBind{isa}Equal"
        platform = next((os for os in ("Linux", "MacOS", "Windows") if isa.endswith(os)), "")
        prefix = f"Libp2p.ShellBind.{isa.removesuffix(platform)}" + ("." + platform if platform else "")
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
    with tempfile.TemporaryDirectory(prefix="shell-bind-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
