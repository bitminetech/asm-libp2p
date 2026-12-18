#!/usr/bin/env python3
"""Check the TCP listener setup Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/shell-listen")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64Linux", "ARM64MacOS", "ARM64Windows", "X86_64Linux", "X86_64MacOS", "X86_64Windows", "RISCV64")
PRIOR_EXPECTED = "64d30360404915d8a508fd572bc49aedb205aee2"
PRIOR_CANDIDATE = "fbd7a3f22631850ad591176cd2c0dcf20ebf8004"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("BehaviourPenaltyRISCV64Decode", "IdxAddARM64Steps", "IdxFindLayout", "IdxFindReference",
     "IdxFindX86_64Steps", "KeepOutboundRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference",
     "PeerEvictX86_64Steps", "PeerReleaseReference", "QEventRISCV64Decode",
     "QEventRISCV64Interleavings", "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings",
     "RISCV64FFlags", "ShellConnEventReference", "ShellFcntlARM64Steps", "ShellFcntlX86_64Effect",
     "ShellLayoutRISCV64Decode", "ShellLayoutRISCV64Interleavings", "ShellLayoutReference",
     "ShellNonblockARM64Steps", "ShellNonblockX86_64Effect", "ShellPrepareARM64Steps",
     "ShellPrepareX86_64Effect", "ShellSocketARM64MacOSSteps", "ShellSocketARM64WindowsSteps",
     "ShellSocketX86_64MacOSEffect", "ShellSocketX86_64WindowsEffect", "ShellUdpReadRISCV64Decode",
     "ShellUdpReadRISCV64Interleavings",),
    ("BehaviourPenaltyRISCV64Fetch", "IdxAddARM64Frame", "IdxFindBounds", "IdxFindX86_64Locality",
     "IdxFindX86_64Segments", "KeepOutboundRISCV64Fetch", "PeerEvictARM64Segments",
     "PeerEvictX86_64Segments", "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenFindReference",
     "ShellFcntlARM64Segments", "ShellFcntlX86_64Segments", "ShellLayoutARM64Steps",
     "ShellLayoutRISCV64Fetch", "ShellLayoutRISCV64Steps", "ShellNonblockARM64Segments",
     "ShellNonblockX86_64Segments", "ShellPrepareARM64Segments", "ShellPrepareX86_64Segments",
     "ShellSocketARM64MacOSSegments", "ShellSocketARM64WindowsSegments",
     "ShellSocketX86_64MacOSSegments", "ShellSocketX86_64WindowsSegments", "ShellUdpReadRISCV64Fetch",
     "ShellUdpReadRISCV64Steps",),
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
     "ShellNonblockARM64Memory", "ShellNonblockX86_64Send",),
    ("KeepOutboundRISCV64BranchOps", "ShellFcntlARM64Send", "ShellFcntlX86_64Send",
     "ShellNonblockARM64Send", "ShellNonblockX86_64Receive",),
    ("ShellFcntlARM64Receive", "ShellFcntlX86_64Receive", "ShellNonblockARM64Receive",
     "ShellNonblockX86_64Equal",),
    ("ShellFcntlARM64Equal", "ShellFcntlX86_64Equal", "ShellNonblockARM64Equal",
     "ShellSocketX86_64WindowsMemory",),
    ("ShellPrepareARM64Memory", "ShellPrepareX86_64Memory", "ShellSocketARM64WindowsMemory",
     "ShellSocketX86_64WindowsEntry",),
    ("ShellPrepareARM64Entry", "ShellPrepareX86_64Entry", "ShellSocketARM64WindowsEntry",
     "ShellSocketX86_64WindowsNative",),
    ("ShellPrepareARM64Control", "ShellPrepareX86_64Control", "ShellSocketARM64WindowsNative",
     "ShellSocketX86_64WindowsLaunch",),
    ("ShellPrepareARM64First", "ShellPrepareX86_64First", "ShellSocketARM64WindowsLaunch",
     "ShellSocketX86_64WindowsOpen",),
    ("ShellPrepareARM64Second", "ShellPrepareX86_64Second", "ShellSocketARM64WindowsOpen",
     "ShellSocketX86_64WindowsRoute",),
    ("ShellPrepareARM64Option", "ShellPrepareX86_64Option", "ShellSocketARM64WindowsRoute",
     "ShellSocketX86_64WindowsCapture",),
    ("ShellPrepareARM64Exit", "ShellPrepareX86_64Exit", "ShellSocketARM64WindowsCapture",
     "ShellSocketX86_64WindowsExit",),
    ("ShellPrepareARM64Failure", "ShellPrepareX86_64Failure", "ShellSocketARM64WindowsExit",
     "ShellSocketX86_64WindowsDone",),
    ("ShellPrepareARM64Store", "ShellPrepareX86_64Store", "ShellSocketARM64WindowsDone",
     "ShellSocketX86_64WindowsConfigure",),
    ("ShellPrepareARM64Equal", "ShellPrepareX86_64Equal", "ShellSocketARM64WindowsConfigure",
     "ShellSocketX86_64WindowsEqual",),
    ("ShellSocketARM64MacOSChild", "ShellSocketARM64MacOSMemory", "ShellSocketARM64WindowsEqual",
     "ShellSocketX86_64MacOSChild", "ShellSocketX86_64MacOSMemory",),
    ("ShellSocketARM64MacOSEntry", "ShellSocketX86_64MacOSEntry",),
    ("ShellSocketARM64MacOSNative", "ShellSocketX86_64MacOSNative",),
    ("ShellSocketARM64MacOSLaunch", "ShellSocketX86_64MacOSLaunch",),
    ("ShellSocketARM64MacOSOpen", "ShellSocketX86_64MacOSOpen",),
    ("ShellSocketARM64MacOSRoute", "ShellSocketX86_64MacOSRoute",),
    ("ShellSocketARM64MacOSCapture", "ShellSocketX86_64MacOSCapture",),
    ("ShellSocketARM64MacOSExit", "ShellSocketX86_64MacOSExit",),
    ("ShellSocketARM64MacOSDone", "ShellSocketX86_64MacOSDone",),
    ("ShellSocketARM64MacOSConfigure", "ShellSocketX86_64MacOSConfigure",),
    ("ShellSocketARM64MacOSEqual", "ShellSocketX86_64MacOSEqual",),
)
EXPECTED = (
    ("Models/MuxRstRISCV64", "Models/QStreamOfRISCV64", "Models/RISCV64FFlags",
     "Models/ShellListenRISCV64", "Models/ShellUdpReadRISCV64", "Proofs/ShellAddressRISCV64Validate",
     "Proofs/ShellAddressX86_64Validate", "Proofs/ShellSockaddrARM64Memory",
     "Proofs/ShellSockaddrRISCV64Prepare", "Proofs/ShellSockaddrX86_64Path", "Reference/Hash",
     "Reference/IdxAdd", "Reference/KeepOutbound", "Reference/McArgs", "Reference/PeerRelease",
     "Reference/QStreamBind", "Reference/SeenArgs", "Reference/ShellConnEvent",
     "Reference/ShellFcntl", "Reference/ShellLayout", "Reference/ShellNonblock",
     "Reference/ShellUdpRead", "Reference/ShellWsaEnd", "Requirements/ShellAddressARM64Equal",
     "Requirements/ShellAddressRISCV64Equal", "Requirements/ShellAddressX86_64Equal",
     "Requirements/ShellSockaddrARM64Equal", "Requirements/ShellSockaddrRISCV64Equal",
     "Requirements/ShellSockaddrX86_64Equal",),
    ("Models/BehaviourPenaltyRISCV64", "Models/IdxAddARM64", "Models/MuxRstRISCV64RAM",
     "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64", "Models/ShellFcntlARM64",
     "Models/ShellFcntlX86_64", "Models/ShellLayoutRISCV64Call", "Models/ShellNonblockARM64",
     "Models/ShellNonblockX86_64", "Models/ShellUdpReadPlan", "Models/ShellWsaEndARM64",
     "Models/ShellWsaEndX86_64", "Proofs/ShellAddressARM64Path", "Proofs/ShellAddressRISCV64Fields",
     "Proofs/ShellAddressX86_64Finish", "Proofs/ShellSockaddrARM64Path",
     "Proofs/ShellSockaddrRISCV64Select", "Proofs/ShellSockaddrX86_64Operands", "Reference/IdxFind",
     "Reference/PeerEvict", "Reference/QStreamOf", "Reference/ShellPrepare",),
    ("Models/IdxAddARM64Contract", "Models/IdxFindX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/ShellLayoutRISCV64Schedule",
     "Models/ShellPrepareARM64", "Models/ShellPrepareX86_64", "Models/ShellUdpReadRISCV64Contract",
     "Proofs/ShellAddressARM64Validate", "Proofs/ShellAddressRISCV64IPv6",
     "Proofs/ShellAddressX86_64Body", "Proofs/ShellSockaddrARM64Execution",
     "Proofs/ShellSockaddrRISCV64Result", "Proofs/ShellSockaddrX86_64Prepare", "Reference/SeenFind",
     "Reference/ShellSocket", "Requirements/KeepOutboundRISCV64", "Requirements/QStreamOfRISCV64",),
    ("Models/IdxFindX86_64Contract", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/QStreamOfRISCV64Schedule", "Models/ShellFcntlX86_64Contract",
     "Models/ShellNonblockX86_64Contract", "Models/ShellSocketARM64MacOS",
     "Models/ShellSocketARM64Windows", "Models/ShellSocketX86_64MacOS",
     "Models/ShellSocketX86_64Windows", "Models/ShellUdpReadRISCV64Schedule",
     "Models/ShellWsaEndX86_64Contract", "Proofs/ShellAddressARM64Finish",
     "Proofs/ShellAddressARM64IPv4", "Proofs/ShellAddressRISCV64Finish",
     "Proofs/ShellAddressX86_64Execution", "Proofs/ShellSockaddrARM64Result",
     "Proofs/ShellSockaddrRISCV64Finish", "Proofs/ShellSockaddrX86_64Result", "Reference/ShellListen",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/ShellLayoutRISCV64Equal",),
    ("Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract", "Models/ShellFcntlARM64Run",
     "Models/ShellListenARM64Linux", "Models/ShellListenARM64MacOS", "Models/ShellListenARM64Windows",
     "Models/ShellListenContract", "Models/ShellListenX86_64Linux", "Models/ShellListenX86_64MacOS",
     "Models/ShellListenX86_64Windows", "Models/ShellNonblockARM64Run", "Models/ShellPrepareARM64Run",
     "Models/ShellPrepareX86_64Contract", "Models/ShellSocketARM64MacOSRun",
     "Models/ShellSocketARM64WindowsRun", "Models/ShellSocketX86_64MacOSContract",
     "Models/ShellSocketX86_64WindowsContract", "Models/ShellWsaEndARM64Run",
     "Proofs/ShellAddressARM64IPv6", "Proofs/ShellAddressRISCV64Execution",
     "Proofs/ShellAddressX86_64Concurrency", "Proofs/ShellSockaddrARM64Locality",
     "Proofs/ShellSockaddrRISCV64Equal", "Proofs/ShellSockaddrX86_64Concurrency",
     "Requirements/IdxFindX86_64Equal", "Requirements/ShellFcntlX86_64Equal",
     "Requirements/ShellNonblockX86_64Equal",),
    ("Models/ShellFcntlARM64Contract", "Models/ShellListenARM64LinuxRun",
     "Models/ShellListenARM64MacOSRun", "Models/ShellListenARM64WindowsRun",
     "Models/ShellListenRISCV64Contract", "Models/ShellListenX86_64LinuxContract",
     "Models/ShellListenX86_64MacOSContract", "Models/ShellListenX86_64WindowsContract",
     "Models/ShellNonblockARM64Contract", "Models/ShellPrepareX86_64Trace",
     "Models/ShellSocketX86_64MacOSBoundary", "Models/ShellSocketX86_64WindowsBoundary",
     "Models/ShellWsaEndARM64Contract", "Proofs/ShellAddressARM64Execution",
     "Proofs/ShellAddressRISCV64Equal", "Proofs/ShellAddressX86_64Equal",
     "Proofs/ShellSockaddrARM64Concurrency", "Proofs/ShellSockaddrX86_64Equal",),
    ("Models/ShellListenARM64LinuxBoundary", "Models/ShellListenARM64MacOSBoundary",
     "Models/ShellListenARM64WindowsBoundary", "Models/ShellListenRISCV64Schedule",
     "Models/ShellListenX86_64LinuxBoundary", "Models/ShellListenX86_64MacOSBoundary",
     "Models/ShellListenX86_64WindowsBoundary", "Models/ShellPrepareARM64Contract",
     "Models/ShellSocketARM64WindowsBoundary", "Models/ShellSocketX86_64MacOSTrace",
     "Models/ShellSocketX86_64WindowsTrace", "Proofs/ShellAddressARM64Locality",
     "Proofs/ShellSockaddrARM64Equal", "Requirements/ShellFcntlARM64Equal",
     "Requirements/ShellNonblockARM64Equal", "Requirements/ShellPrepareX86_64Equal",),
    ("Models/ShellListenARM64LinuxTrace", "Models/ShellListenARM64MacOSTrace",
     "Models/ShellListenARM64WindowsTrace", "Models/ShellListenRISCV64Dispatch",
     "Models/ShellListenX86_64LinuxTrace", "Models/ShellListenX86_64MacOSTrace",
     "Models/ShellListenX86_64WindowsTrace", "Models/ShellPrepareARM64Trace",
     "Models/ShellSocketARM64MacOSBoundary", "Models/ShellSocketARM64WindowsTrace",
     "Proofs/ShellAddressARM64Concurrency", "Requirements/ShellSocketX86_64MacOSEqual",
     "Requirements/ShellSocketX86_64WindowsEqual",),
    ("Models/ShellListenARM64LinuxNative", "Models/ShellListenARM64MacOSNative",
     "Models/ShellListenARM64WindowsNative", "Models/ShellListenRISCV64Native",
     "Models/ShellListenX86_64LinuxNative", "Models/ShellListenX86_64MacOSNative",
     "Models/ShellListenX86_64WindowsNative", "Models/ShellSocketARM64MacOSTrace",
     "Proofs/ShellAddressARM64Equal", "Requirements/ShellPrepareARM64Equal",
     "Requirements/ShellSocketARM64WindowsEqual",),
    ("Models/ShellListenARM64LinuxAccess", "Models/ShellListenARM64MacOSAccess",
     "Models/ShellListenARM64WindowsAccess", "Models/ShellListenRISCV64Cycle",
     "Models/ShellListenX86_64LinuxAccess", "Models/ShellListenX86_64MacOSAccess",
     "Models/ShellListenX86_64WindowsAccess", "Requirements/ShellSocketARM64MacOSEqual",),
    ("Models/ShellListenARM64LinuxConverted", "Models/ShellListenARM64LinuxEncoded",
     "Models/ShellListenARM64LinuxService", "Models/ShellListenARM64MacOSConverted",
     "Models/ShellListenARM64MacOSEncoded", "Models/ShellListenARM64MacOSService",
     "Models/ShellListenARM64WindowsConverted", "Models/ShellListenARM64WindowsEncoded",
     "Models/ShellListenARM64WindowsService", "Models/ShellListenRISCV64Network",
     "Models/ShellListenX86_64LinuxConverted", "Models/ShellListenX86_64LinuxEncoded",
     "Models/ShellListenX86_64LinuxService", "Models/ShellListenX86_64MacOSConverted",
     "Models/ShellListenX86_64MacOSEncoded", "Models/ShellListenX86_64MacOSService",
     "Models/ShellListenX86_64WindowsConverted", "Models/ShellListenX86_64WindowsEncoded",
     "Models/ShellListenX86_64WindowsService",),
    ("Models/ShellListenARM64LinuxNetwork", "Models/ShellListenARM64MacOSNetwork",
     "Models/ShellListenARM64WindowsNetwork", "Models/ShellListenRISCV64Report",
     "Models/ShellListenX86_64LinuxNetwork", "Models/ShellListenX86_64MacOSNetwork",
     "Models/ShellListenX86_64WindowsNetwork",),
    ("Models/ShellListenARM64LinuxDispatch", "Models/ShellListenARM64MacOSDispatch",
     "Models/ShellListenARM64WindowsDispatch", "Models/ShellListenX86_64LinuxDispatch",
     "Models/ShellListenX86_64MacOSDispatch", "Models/ShellListenX86_64WindowsDispatch",
     "Requirements/ShellListenRISCV64Equal",),
    ("Requirements/ShellListenARM64LinuxEqual", "Requirements/ShellListenARM64MacOSEqual",
     "Requirements/ShellListenARM64WindowsEqual", "Requirements/ShellListenX86_64LinuxEqual",
     "Requirements/ShellListenX86_64MacOSEqual", "Requirements/ShellListenX86_64WindowsEqual",),
)
SUBMISSION = (
    ("ShellListenARM64LinuxSteps", "ShellListenARM64MacOSPreserve", "ShellListenARM64MacOSSteps",
     "ShellListenARM64WindowsPreserve", "ShellListenARM64WindowsSteps", "ShellListenContract",
     "ShellListenRISCV64Decode", "ShellListenRISCV64Interleavings", "ShellListenX86_64LinuxEffect",
     "ShellListenX86_64MacOSEffect", "ShellListenX86_64WindowsEffect",),
    ("ShellListenARM64LinuxSegments", "ShellListenARM64MacOSSegments",
     "ShellListenARM64WindowsSegments", "ShellListenRISCV64Fetch", "ShellListenRISCV64Steps",
     "ShellListenX86_64LinuxSegments", "ShellListenX86_64MacOSSegments",
     "ShellListenX86_64WindowsSegments",),
    ("ShellListenARM64LinuxMemory", "ShellListenARM64MacOSMemory", "ShellListenARM64WindowsMemory",
     "ShellListenRISCV64RAM", "ShellListenX86_64LinuxMemory", "ShellListenX86_64MacOSMemory",
     "ShellListenX86_64WindowsMemory",),
    ("ShellListenARM64LinuxSave", "ShellListenARM64MacOSSave", "ShellListenARM64WindowsSave",
     "ShellListenRISCV64Boundary", "ShellListenX86_64LinuxSave", "ShellListenX86_64MacOSSave",
     "ShellListenX86_64WindowsSave",),
    ("ShellListenARM64LinuxLeave", "ShellListenARM64MacOSLeave", "ShellListenARM64WindowsLeave",
     "ShellListenRISCV64Locality", "ShellListenX86_64LinuxLeave", "ShellListenX86_64MacOSLeave",
     "ShellListenX86_64WindowsLeave",),
    ("ShellListenARM64LinuxWorkspace", "ShellListenARM64MacOSWorkspace",
     "ShellListenARM64WindowsWorkspace", "ShellListenRISCV64Path", "ShellListenX86_64LinuxWorkspace",
     "ShellListenX86_64MacOSWorkspace", "ShellListenX86_64WindowsWorkspace",),
    ("ShellListenARM64LinuxClear", "ShellListenARM64LinuxStart", "ShellListenARM64MacOSClear",
     "ShellListenARM64MacOSStart", "ShellListenARM64WindowsClear", "ShellListenARM64WindowsStart",
     "ShellListenRISCV64Observations", "ShellListenRISCV64Scalar", "ShellListenX86_64LinuxClear",
     "ShellListenX86_64LinuxStart", "ShellListenX86_64MacOSClear", "ShellListenX86_64MacOSStart",
     "ShellListenX86_64WindowsClear", "ShellListenX86_64WindowsStart",),
    ("ShellListenARM64LinuxBranches", "ShellListenARM64MacOSBranches",
     "ShellListenARM64WindowsBranches", "ShellListenRISCV64Branches", "ShellListenRISCV64Ops",
     "ShellListenRISCV64Store", "ShellListenX86_64LinuxBranches", "ShellListenX86_64MacOSBranches",
     "ShellListenX86_64WindowsBranches",),
    ("ShellListenARM64LinuxBindArgs", "ShellListenARM64LinuxErrorArgs",
     "ShellListenARM64LinuxInstall", "ShellListenARM64LinuxOptionArgs", "ShellListenARM64LinuxResult",
     "ShellListenARM64LinuxSocketArgs", "ShellListenARM64MacOSBindArgs",
     "ShellListenARM64MacOSErrorArgs", "ShellListenARM64MacOSInstall",
     "ShellListenARM64MacOSOptionArgs", "ShellListenARM64MacOSResult",
     "ShellListenARM64MacOSSocketArgs", "ShellListenARM64WindowsBindArgs",
     "ShellListenARM64WindowsErrorArgs", "ShellListenARM64WindowsInstall",
     "ShellListenARM64WindowsOptionArgs", "ShellListenARM64WindowsResult",
     "ShellListenARM64WindowsSocketArgs", "ShellListenRISCV64Return",
     "ShellListenX86_64LinuxBindArgs", "ShellListenX86_64LinuxErrorArgs",
     "ShellListenX86_64LinuxInstall", "ShellListenX86_64LinuxOptionArgs",
     "ShellListenX86_64LinuxResult", "ShellListenX86_64LinuxSocketArgs",
     "ShellListenX86_64MacOSBindArgs", "ShellListenX86_64MacOSErrorArgs",
     "ShellListenX86_64MacOSInstall", "ShellListenX86_64MacOSOptionArgs",
     "ShellListenX86_64MacOSResult", "ShellListenX86_64MacOSSocketArgs",
     "ShellListenX86_64WindowsBindArgs", "ShellListenX86_64WindowsErrorArgs",
     "ShellListenX86_64WindowsInstall", "ShellListenX86_64WindowsOptionArgs",
     "ShellListenX86_64WindowsResult", "ShellListenX86_64WindowsSocketArgs",),
    ("ShellListenARM64LinuxBridge", "ShellListenARM64MacOSBridge", "ShellListenARM64WindowsBridge",
     "ShellListenRISCV64Control", "ShellListenX86_64LinuxBridge", "ShellListenX86_64MacOSBridge",
     "ShellListenX86_64WindowsBridge",),
    ("ShellListenARM64LinuxConvert", "ShellListenARM64LinuxEncode", "ShellListenARM64LinuxReady",
     "ShellListenARM64MacOSConvert", "ShellListenARM64MacOSEncode", "ShellListenARM64MacOSReady",
     "ShellListenARM64WindowsConvert", "ShellListenARM64WindowsEncode",
     "ShellListenARM64WindowsReady", "ShellListenRISCV64Memory", "ShellListenX86_64LinuxConvert",
     "ShellListenX86_64LinuxEncode", "ShellListenX86_64LinuxReady", "ShellListenX86_64MacOSConvert",
     "ShellListenX86_64MacOSEncode", "ShellListenX86_64MacOSReady", "ShellListenX86_64WindowsConvert",
     "ShellListenX86_64WindowsEncode", "ShellListenX86_64WindowsReady",),
    ("ShellListenARM64LinuxReply", "ShellListenARM64MacOSReply", "ShellListenARM64WindowsReply",
     "ShellListenRISCV64Address", "ShellListenRISCV64BindSocket", "ShellListenRISCV64Capacity",
     "ShellListenRISCV64Clear", "ShellListenRISCV64CloseSocket", "ShellListenRISCV64Enter",
     "ShellListenRISCV64Failure", "ShellListenRISCV64FamilyTest", "ShellListenRISCV64Install",
     "ShellListenRISCV64Ipv6", "ShellListenRISCV64KeepSocket", "ShellListenRISCV64Leave",
     "ShellListenRISCV64ListenOpt", "ShellListenRISCV64ListenSocket", "ShellListenRISCV64LocalName",
     "ShellListenRISCV64Ok", "ShellListenRISCV64OpenFailed", "ShellListenRISCV64OpenSocket",
     "ShellListenRISCV64Sockaddr", "ShellListenRISCV64V6", "ShellListenRISCV64V6Test",
     "ShellListenX86_64LinuxReply", "ShellListenX86_64MacOSReply", "ShellListenX86_64WindowsReply",),
    ("ShellListenARM64LinuxInvoke", "ShellListenARM64MacOSInvoke", "ShellListenARM64WindowsInvoke",
     "ShellListenRISCV64Frame", "ShellListenX86_64LinuxInvoke", "ShellListenX86_64MacOSInvoke",
     "ShellListenX86_64WindowsInvoke",),
    ("ShellListenARM64LinuxReport", "ShellListenARM64MacOSReport", "ShellListenARM64WindowsReport",
     "ShellListenRISCV64Start", "ShellListenX86_64LinuxReport", "ShellListenX86_64MacOSReport",
     "ShellListenX86_64WindowsReport",),
    ("ShellListenARM64LinuxDecision", "ShellListenARM64MacOSDecision",
     "ShellListenARM64WindowsDecision", "ShellListenRISCV64Held", "ShellListenX86_64LinuxDecision",
     "ShellListenX86_64MacOSDecision", "ShellListenX86_64WindowsDecision",),
    ("ShellListenARM64LinuxRun", "ShellListenARM64MacOSRun", "ShellListenARM64WindowsRun",
     "ShellListenRISCV64Bridge", "ShellListenRISCV64Invoke", "ShellListenX86_64LinuxRun",
     "ShellListenX86_64MacOSRun", "ShellListenX86_64WindowsRun",),
    ("ShellListenARM64LinuxEqual", "ShellListenARM64MacOSEqual", "ShellListenARM64WindowsEqual",
     "ShellListenRISCV64Encode", "ShellListenRISCV64Finish", "ShellListenX86_64LinuxEqual",
     "ShellListenX86_64MacOSEqual", "ShellListenX86_64WindowsEqual",),
    ("ShellListenRISCV64Calls",),
    ("ShellListenRISCV64Routes",),
    ("ShellListenRISCV64Decision",),
    ("ShellListenRISCV64Run",),
    ("ShellListenRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ShellListen" then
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
    if len(prior) != 8250:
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
        filename = f"ShellListen{isa}Equal"
        platform = next((os for os in ("Linux", "MacOS", "Windows") if isa.endswith(os)), "")
        prefix = f"Libp2p.ShellListen.{isa.removesuffix(platform)}" + ("." + platform if platform else "")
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
    with tempfile.TemporaryDirectory(prefix="shell-listen-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
