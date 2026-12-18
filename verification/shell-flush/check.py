#!/usr/bin/env python3
"""Check the nonblocking send and event accounting Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/shell-flush")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64Linux", "ARM64MacOS", "ARM64Windows", "X86_64Linux", "X86_64MacOS", "X86_64Windows", "RISCV64")
PRIOR_EXPECTED = "b5a8907855fb4b888e5ef41de5daa3654d6c5308"
PRIOR_CANDIDATE = "da87c6d06d1d0b944d95b9f66c1e7b8ef1c4144b"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("IdxAddARM64Steps", "IdxFindLayout", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "ShellConnEventRISCV64Decode",
     "ShellConnEventRISCV64Interleavings", "ShellConnEventReference", "ShellConnEventX86_64Steps",
     "ShellDropARM64LinuxSteps", "ShellDropARM64MacOSSteps", "ShellDropARM64WindowsSteps",
     "ShellDropRISCV64Decode", "ShellDropRISCV64Interleavings", "ShellDropX86_64LinuxEffect",
     "ShellDropX86_64MacOSEffect", "ShellDropX86_64WindowsEffect", "ShellLayoutRISCV64Decode",
     "ShellLayoutRISCV64Interleavings", "ShellLayoutReference", "ShellMoveReference",),
    ("IdxAddARM64Frame", "IdxFindBounds", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "PeerEvictARM64Segments", "PeerEvictX86_64Segments",
     "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenFindReference", "ShellConnEventRISCV64Fetch",
     "ShellConnEventRISCV64Steps", "ShellConnEventX86_64Locality", "ShellConnEventX86_64Segments",
     "ShellDropARM64LinuxSegments", "ShellDropARM64MacOSSegments", "ShellDropARM64WindowsSegments",
     "ShellDropRISCV64Fetch", "ShellDropRISCV64Steps", "ShellDropX86_64LinuxSegments",
     "ShellDropX86_64MacOSSegments", "ShellDropX86_64WindowsSegments", "ShellLayoutARM64Steps",
     "ShellLayoutRISCV64Fetch", "ShellLayoutRISCV64Steps", "ShellMoveARM64Equal",
     "ShellMoveRISCV64Equal", "ShellMoveX86_64Equal",),
    ("IdxFindAccess", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "PeerReleaseARM64Steps",
     "QEventRISCV64Boundary", "QEventRISCV64Steps", "QStreamOfRISCV64Boundary",
     "QStreamOfRISCV64Steps", "ShellConnEventARM64Steps", "ShellConnEventRISCV64RAM",
     "ShellConnEventX86_64Memory", "ShellConnEventX86_64Schedule", "ShellDropRISCV64RAM",
     "ShellLayoutRISCV64RAM",),
    ("IdxFindX86_64Bytes", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QStreamOfRISCV64Support", "SeenFindTransport",
     "ShellConnEventARM64Frame", "ShellConnEventARM64Schedule", "ShellConnEventRISCV64Boundary",
     "ShellConnEventX86_64Call", "ShellDropRISCV64Boundary", "ShellLayoutRISCV64Scalar",),
    ("IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary", "PeerReleaseARM64Loop",
     "ShellConnEventARM64Memory", "ShellConnEventRISCV64Locality", "ShellConnEventX86_64Equal",
     "ShellDropRISCV64Locality", "ShellLayoutRISCV64Boundary",),
    ("IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "PeerReleaseARM64Call",
     "ShellConnEventARM64Call", "ShellConnEventRISCV64Path", "ShellDropRISCV64Path",
     "ShellLayoutRISCV64Locality",),
    ("IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "PeerReleaseARM64Equal",
     "ShellConnEventARM64Equal", "ShellConnEventRISCV64Observations", "ShellConnEventRISCV64Scalar",
     "ShellDropRISCV64Observations", "ShellDropRISCV64Scalar", "ShellLayoutRISCV64Path",),
    ("KeepOutboundRISCV64Access", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",
     "ShellConnEventRISCV64Branches", "ShellConnEventRISCV64Ops", "ShellDropRISCV64Branches",
     "ShellDropRISCV64Ops", "ShellDropRISCV64Store", "ShellLayoutRISCV64Equal",),
    ("KeepOutboundRISCV64Memory", "ShellConnEventRISCV64Setup", "ShellConnEventRISCV64Store",
     "ShellDropARM64LinuxMemory", "ShellDropARM64MacOSMemory", "ShellDropARM64WindowsMemory",
     "ShellDropRISCV64Setup", "ShellDropX86_64LinuxMemory", "ShellDropX86_64MacOSMemory",
     "ShellDropX86_64WindowsMemory",),
    ("KeepOutboundRISCV64BranchOps", "ShellConnEventRISCV64Return", "ShellDropARM64LinuxCheck",
     "ShellDropARM64MacOSCheck", "ShellDropARM64WindowsCheck", "ShellDropRISCV64Return",
     "ShellDropX86_64LinuxCheck", "ShellDropX86_64MacOSCheck", "ShellDropX86_64WindowsCheck",),
    ("ShellConnEventRISCV64Call", "ShellDropARM64LinuxTake", "ShellDropARM64MacOSTake",
     "ShellDropARM64WindowsTake", "ShellDropRISCV64Call", "ShellDropX86_64LinuxTake",
     "ShellDropX86_64MacOSTake", "ShellDropX86_64WindowsTake",),
    ("ShellConnEventRISCV64Equal", "ShellDropARM64LinuxExit", "ShellDropARM64MacOSExit",
     "ShellDropARM64WindowsExit", "ShellDropRISCV64Equal", "ShellDropX86_64LinuxExit",
     "ShellDropX86_64MacOSExit", "ShellDropX86_64WindowsExit",),
    ("ShellDropARM64LinuxNative", "ShellDropARM64MacOSNative", "ShellDropARM64WindowsNative",
     "ShellDropX86_64LinuxNative", "ShellDropX86_64MacOSNative", "ShellDropX86_64WindowsNative",),
    ("ShellDropARM64LinuxEqual", "ShellDropARM64MacOSEqual", "ShellDropARM64WindowsEqual",
     "ShellDropX86_64LinuxEqual", "ShellDropX86_64MacOSEqual", "ShellDropX86_64WindowsEqual",),
)
EXPECTED = (
    ("Models/CopyRISCV64", "Models/MuxRstRISCV64", "Models/QStreamOfRISCV64",
     "Models/ShellConnEventRISCV64", "Models/ShellDropRISCV64", "Models/ShellFlushRISCV64",
     "Reference/Copy", "Reference/Hash", "Reference/IdxAdd", "Reference/KeepOutbound",
     "Reference/McArgs", "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs",
     "Reference/ShellConnEvent", "Reference/ShellLayout",),
    ("Models/Copy", "Models/IdxAddARM64", "Models/MuxRstRISCV64RAM", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/ShellConnEventARM64", "Models/ShellConnEventX86_64",
     "Models/ShellLayoutRISCV64Call", "Proofs/CopyRISCV64Decode", "Reference/IdxFind",
     "Reference/PeerEvict", "Reference/QStreamOf", "Reference/ShellDrop", "Reference/ShellMove",),
    ("Models/CopyARM64", "Models/CopyRISCV64Contract", "Models/CopyX86_64",
     "Models/IdxAddARM64Contract", "Models/IdxFindX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/ShellConnEventARM64Contract",
     "Models/ShellConnEventRISCV64Contract", "Models/ShellConnEventX86_64Contract",
     "Models/ShellDropARM64Linux", "Models/ShellDropARM64MacOS", "Models/ShellDropARM64Windows",
     "Models/ShellDropRISCV64Contract", "Models/ShellDropX86_64Linux", "Models/ShellDropX86_64MacOS",
     "Models/ShellDropX86_64Windows", "Models/ShellLayoutRISCV64Schedule", "Proofs/Copy",
     "Proofs/CopyRISCV64Scalar", "Reference/SeenFind", "Reference/ShellFlush",
     "Requirements/KeepOutboundRISCV64", "Requirements/QStreamOfRISCV64",),
    ("Models/CopyARM64Trace", "Models/CopyX86_64Access", "Models/IdxFindX86_64Contract",
     "Models/PeerEvictARM64", "Models/PeerEvictX86_64", "Models/QStreamOfRISCV64Schedule",
     "Models/ShellConnEventRISCV64Schedule", "Models/ShellDropRISCV64Schedule",
     "Models/ShellDropX86_64LinuxContract", "Models/ShellDropX86_64MacOSContract",
     "Models/ShellDropX86_64WindowsContract", "Models/ShellFlushARM64Linux",
     "Models/ShellFlushARM64MacOS", "Models/ShellFlushARM64Windows", "Models/ShellFlushPlan",
     "Models/ShellFlushX86_64Linux", "Models/ShellFlushX86_64MacOS", "Models/ShellFlushX86_64Windows",
     "Proofs/CopyARM64Steps", "Proofs/CopyLayout", "Proofs/CopyRISCV64Fetch",
     "Requirements/CopyRISCV64Equal", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal", "Requirements/ShellConnEventARM64Equal",
     "Requirements/ShellConnEventX86_64Equal", "Requirements/ShellLayoutRISCV64Equal",),
    ("Models/CopyARM64Contract", "Models/CopyX86_64Contract", "Models/PeerEvictARM64Contract",
     "Models/PeerEvictX86_64Contract", "Models/ShellDropARM64LinuxRun",
     "Models/ShellDropARM64MacOSRun", "Models/ShellDropARM64WindowsRun",
     "Models/ShellDropRISCV64Close", "Models/ShellDropX86_64LinuxBoundary",
     "Models/ShellDropX86_64MacOSBoundary", "Models/ShellDropX86_64WindowsBoundary",
     "Models/ShellFlushARM64LinuxRun", "Models/ShellFlushARM64MacOSRun",
     "Models/ShellFlushARM64WindowsRun", "Models/ShellFlushRISCV64Contract",
     "Models/ShellFlushX86_64LinuxContract", "Models/ShellFlushX86_64MacOSContract",
     "Models/ShellFlushX86_64WindowsContract", "Proofs/CopyRISCV64Branches",
     "Requirements/IdxFindX86_64Equal", "Requirements/ShellConnEventRISCV64Equal",
     "Requirements/ShellMoveRISCV64Equal",),
    ("Models/ShellDropARM64LinuxBoundary", "Models/ShellDropARM64MacOSBoundary",
     "Models/ShellDropARM64WindowsBoundary", "Models/ShellDropX86_64LinuxTrace",
     "Models/ShellDropX86_64MacOSTrace", "Models/ShellDropX86_64WindowsTrace",
     "Models/ShellFlushARM64LinuxBoundary", "Models/ShellFlushARM64MacOSBoundary",
     "Models/ShellFlushARM64WindowsBoundary", "Models/ShellFlushRISCV64Schedule",
     "Models/ShellFlushX86_64LinuxBoundary", "Models/ShellFlushX86_64MacOSBoundary",
     "Models/ShellFlushX86_64WindowsBoundary", "Proofs/CopyARM64Trace", "Proofs/CopyRISCV64Memory",
     "Proofs/CopyX86_64Steps", "Requirements/CopyARM64Equal", "Requirements/CopyX86_64Equal",
     "Requirements/ShellDropRISCV64Equal",),
    ("Models/ShellDropARM64LinuxTrace", "Models/ShellDropARM64MacOSTrace",
     "Models/ShellDropARM64WindowsTrace", "Models/ShellFlushARM64LinuxTrace",
     "Models/ShellFlushARM64MacOSTrace", "Models/ShellFlushARM64WindowsTrace",
     "Models/ShellFlushRISCV64Trace", "Models/ShellFlushX86_64LinuxTrace",
     "Models/ShellFlushX86_64MacOSTrace", "Models/ShellFlushX86_64WindowsTrace",
     "Proofs/CopyARM64Loop", "Proofs/CopyRISCV64Retire", "Proofs/CopyX86_64Trace",
     "Requirements/ShellDropX86_64LinuxEqual", "Requirements/ShellDropX86_64MacOSEqual",
     "Requirements/ShellDropX86_64WindowsEqual", "Requirements/ShellMoveARM64Equal",
     "Requirements/ShellMoveX86_64Equal",),
    ("Models/ShellFlushARM64LinuxNative", "Models/ShellFlushARM64MacOSNative",
     "Models/ShellFlushARM64WindowsNative", "Models/ShellFlushRISCV64Dispatch",
     "Models/ShellFlushX86_64LinuxNative", "Models/ShellFlushX86_64MacOSNative",
     "Models/ShellFlushX86_64WindowsNative", "Proofs/CopyARM64Memory", "Proofs/CopyRISCV64RAM",
     "Proofs/CopyX86_64AccessBasic", "Requirements/ShellDropARM64LinuxEqual",
     "Requirements/ShellDropARM64MacOSEqual", "Requirements/ShellDropARM64WindowsEqual",),
    ("Models/ShellFlushARM64LinuxDispatch", "Models/ShellFlushARM64MacOSDispatch",
     "Models/ShellFlushARM64WindowsDispatch", "Models/ShellFlushRISCV64Linked",
     "Models/ShellFlushX86_64LinuxDispatch", "Models/ShellFlushX86_64MacOSDispatch",
     "Models/ShellFlushX86_64WindowsDispatch", "Proofs/CopyARM64Finish",
     "Proofs/CopyRISCV64Registers", "Proofs/CopyX86_64Loop",),
    ("Models/ShellFlushARM64LinuxLaunch", "Models/ShellFlushARM64MacOSLaunch",
     "Models/ShellFlushARM64WindowsLaunch", "Models/ShellFlushRISCV64Report",
     "Models/ShellFlushX86_64LinuxLaunch", "Models/ShellFlushX86_64MacOSLaunch",
     "Models/ShellFlushX86_64WindowsLaunch", "Proofs/CopyARM64Frame", "Proofs/CopyRISCV64Transfer",
     "Proofs/CopyX86_64Finish",),
    ("Models/ShellFlushARM64LinuxLinked", "Models/ShellFlushARM64MacOSLinked",
     "Models/ShellFlushARM64WindowsLinked", "Models/ShellFlushX86_64LinuxLinked",
     "Models/ShellFlushX86_64MacOSLinked", "Models/ShellFlushX86_64WindowsLinked",
     "Proofs/CopyARM64Entry", "Proofs/CopyRISCV64Path", "Proofs/CopyX86_64Entry",
     "Requirements/ShellFlushRISCV64Equal",),
    ("Models/ShellFlushARM64LinuxReport", "Models/ShellFlushARM64MacOSReport",
     "Models/ShellFlushARM64WindowsReport", "Models/ShellFlushX86_64LinuxReport",
     "Models/ShellFlushX86_64MacOSReport", "Models/ShellFlushX86_64WindowsReport",
     "Proofs/CopyARM64Validate", "Proofs/CopyRISCV64LoopTail", "Proofs/CopyRISCV64Trace",
     "Proofs/CopyX86_64Guards",),
    ("Proofs/CopyARM64Plan", "Proofs/CopyRISCV64LoopMemory", "Proofs/CopyX86_64Room",
     "Requirements/ShellFlushARM64LinuxEqual", "Requirements/ShellFlushARM64MacOSEqual",
     "Requirements/ShellFlushARM64WindowsEqual", "Requirements/ShellFlushX86_64LinuxEqual",
     "Requirements/ShellFlushX86_64MacOSEqual", "Requirements/ShellFlushX86_64WindowsEqual",),
    ("Proofs/CopyARM64Call", "Proofs/CopyRISCV64Boundary", "Proofs/CopyX86_64Validate",),
    ("Proofs/CopyARM64Locality", "Proofs/CopyRISCV64Locality", "Proofs/CopyX86_64Frame",),
    ("Proofs/CopyARM64Schedule", "Proofs/CopyRISCV64LocalTransfer", "Proofs/CopyX86_64Access",),
    ("Proofs/CopyARM64ScheduledCall", "Proofs/CopyRISCV64LocalScalar", "Proofs/CopyX86_64Call",),
    ("Proofs/CopyARM64Rights", "Proofs/CopyRISCV64LocalPath", "Proofs/CopyX86_64Memory",),
    ("Proofs/CopyARM64TraceBounds", "Proofs/CopyRISCV64FramedSteps", "Proofs/CopyRISCV64Schedule",
     "Proofs/CopyX86_64Shadow",),
    ("Proofs/CopyARM64Equal", "Proofs/CopyRISCV64Descriptor", "Proofs/CopyX86_64Locality",),
    ("Proofs/CopyRISCV64Pointers", "Proofs/CopyX86_64Schedule",),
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
    ("ShellFlushARM64Copy", "ShellFlushARM64LinuxSteps", "ShellFlushARM64MacOSSteps",
     "ShellFlushARM64WindowsSteps", "ShellFlushPlan", "ShellFlushRISCV64Decode",
     "ShellFlushRISCV64Interleavings", "ShellFlushX86_64Copy", "ShellFlushX86_64LinuxEffect",
     "ShellFlushX86_64MacOSEffect", "ShellFlushX86_64WindowsEffect",),
    ("ShellFlushARM64LinuxSegments", "ShellFlushARM64MacOSSegments", "ShellFlushARM64WindowsSegments",
     "ShellFlushRISCV64Fetch", "ShellFlushRISCV64Steps", "ShellFlushX86_64LinuxSegments",
     "ShellFlushX86_64MacOSSegments", "ShellFlushX86_64WindowsSegments",),
    ("ShellFlushARM64LinuxMemory", "ShellFlushARM64MacOSMemory", "ShellFlushARM64WindowsMemory",
     "ShellFlushRISCV64RAM", "ShellFlushX86_64LinuxMemory", "ShellFlushX86_64MacOSMemory",
     "ShellFlushX86_64WindowsMemory",),
    ("ShellFlushARM64LinuxSave", "ShellFlushARM64MacOSSave", "ShellFlushARM64WindowsSave",
     "ShellFlushRISCV64Boundary", "ShellFlushX86_64LinuxSave", "ShellFlushX86_64MacOSSave",
     "ShellFlushX86_64WindowsSave",),
    ("ShellFlushARM64LinuxLeave", "ShellFlushARM64MacOSLeave", "ShellFlushARM64WindowsLeave",
     "ShellFlushRISCV64Locality", "ShellFlushX86_64LinuxLeave", "ShellFlushX86_64MacOSLeave",
     "ShellFlushX86_64WindowsLeave",),
    ("ShellFlushARM64LinuxStart", "ShellFlushARM64MacOSStart", "ShellFlushARM64WindowsStart",
     "ShellFlushRISCV64Path", "ShellFlushX86_64LinuxStart", "ShellFlushX86_64MacOSStart",
     "ShellFlushX86_64WindowsStart",),
    ("ShellFlushARM64LinuxControl", "ShellFlushARM64MacOSControl", "ShellFlushARM64WindowsControl",
     "ShellFlushRISCV64Observations", "ShellFlushRISCV64Scalar", "ShellFlushX86_64LinuxControl",
     "ShellFlushX86_64MacOSControl", "ShellFlushX86_64WindowsControl",),
    ("ShellFlushARM64LinuxSend", "ShellFlushARM64MacOSSend", "ShellFlushARM64WindowsSend",
     "ShellFlushRISCV64Branches", "ShellFlushRISCV64Ops", "ShellFlushRISCV64Store",
     "ShellFlushX86_64LinuxSend", "ShellFlushX86_64MacOSSend", "ShellFlushX86_64WindowsSend",),
    ("ShellFlushARM64LinuxWorkspace", "ShellFlushARM64MacOSCheck", "ShellFlushARM64MacOSWorkspace",
     "ShellFlushARM64WindowsCheck", "ShellFlushARM64WindowsWorkspace", "ShellFlushRISCV64Return",
     "ShellFlushX86_64LinuxWorkspace", "ShellFlushX86_64MacOSCheck", "ShellFlushX86_64MacOSWorkspace",
     "ShellFlushX86_64WindowsCheck", "ShellFlushX86_64WindowsWorkspace",),
    ("ShellFlushARM64LinuxNative", "ShellFlushARM64MacOSNative", "ShellFlushARM64WindowsNative",
     "ShellFlushRISCV64Control", "ShellFlushX86_64LinuxNative", "ShellFlushX86_64MacOSNative",
     "ShellFlushX86_64WindowsNative",),
    ("ShellFlushARM64LinuxAttempt", "ShellFlushARM64MacOSAttempt", "ShellFlushARM64WindowsAttempt",
     "ShellFlushRISCV64Memory", "ShellFlushX86_64LinuxAttempt", "ShellFlushX86_64MacOSAttempt",
     "ShellFlushX86_64WindowsAttempt",),
    ("ShellFlushARM64LinuxDrain", "ShellFlushARM64MacOSDrain", "ShellFlushARM64WindowsDrain",
     "ShellFlushRISCV64Compact", "ShellFlushRISCV64Count", "ShellFlushRISCV64Credit",
     "ShellFlushRISCV64Drop", "ShellFlushRISCV64Enter", "ShellFlushRISCV64Failed",
     "ShellFlushRISCV64Leave", "ShellFlushRISCV64Length", "ShellFlushRISCV64Notify",
     "ShellFlushRISCV64Ok", "ShellFlushRISCV64Ready", "ShellFlushRISCV64Reply",
     "ShellFlushRISCV64Reserve", "ShellFlushRISCV64Send", "ShellFlushRISCV64Skip",
     "ShellFlushX86_64LinuxDrain", "ShellFlushX86_64MacOSDrain", "ShellFlushX86_64WindowsDrain",),
    ("ShellFlushARM64LinuxBegin", "ShellFlushARM64MacOSBegin", "ShellFlushARM64WindowsBegin",
     "ShellFlushRISCV64Native", "ShellFlushX86_64LinuxBegin", "ShellFlushX86_64MacOSBegin",
     "ShellFlushX86_64WindowsBegin",),
    ("ShellFlushARM64LinuxChild", "ShellFlushARM64MacOSChild", "ShellFlushARM64WindowsChild",
     "ShellFlushRISCV64Result", "ShellFlushX86_64LinuxChild", "ShellFlushX86_64MacOSChild",
     "ShellFlushX86_64WindowsChild",),
    ("ShellFlushARM64LinuxDescriptor", "ShellFlushARM64MacOSDescriptor",
     "ShellFlushARM64WindowsDescriptor", "ShellFlushRISCV64Pump", "ShellFlushX86_64LinuxDescriptor",
     "ShellFlushX86_64MacOSDescriptor", "ShellFlushX86_64WindowsDescriptor",),
    ("ShellFlushARM64LinuxWrite", "ShellFlushARM64MacOSWrite", "ShellFlushARM64WindowsWrite",
     "ShellFlushRISCV64Frame", "ShellFlushX86_64LinuxWrite", "ShellFlushX86_64MacOSWrite",
     "ShellFlushX86_64WindowsWrite",),
    ("ShellFlushARM64LinuxHeader", "ShellFlushARM64MacOSHeader", "ShellFlushARM64WindowsHeader",
     "ShellFlushRISCV64Start", "ShellFlushX86_64LinuxHeader", "ShellFlushX86_64MacOSHeader",
     "ShellFlushX86_64WindowsHeader",),
    ("ShellFlushARM64LinuxEntries", "ShellFlushARM64MacOSEntries", "ShellFlushARM64WindowsEntries",
     "ShellFlushRISCV64Arguments", "ShellFlushX86_64LinuxEntries", "ShellFlushX86_64MacOSEntries",
     "ShellFlushX86_64WindowsEntries",),
    ("ShellFlushARM64LinuxRelease", "ShellFlushARM64MacOSRelease", "ShellFlushARM64WindowsRelease",
     "ShellFlushRISCV64Job", "ShellFlushX86_64LinuxRelease", "ShellFlushX86_64MacOSRelease",
     "ShellFlushX86_64WindowsRelease",),
    ("ShellFlushARM64LinuxReportEvent", "ShellFlushARM64MacOSReportEvent",
     "ShellFlushARM64WindowsReportEvent", "ShellFlushRISCV64Move", "ShellFlushX86_64LinuxReportEvent",
     "ShellFlushX86_64MacOSReportEvent", "ShellFlushX86_64WindowsReportEvent",),
    ("ShellFlushARM64LinuxShift", "ShellFlushARM64MacOSShift", "ShellFlushARM64WindowsShift",
     "ShellFlushRISCV64Hold", "ShellFlushX86_64LinuxShift", "ShellFlushX86_64MacOSShift",
     "ShellFlushX86_64WindowsShift",),
    ("ShellFlushARM64LinuxCount", "ShellFlushARM64MacOSCount", "ShellFlushARM64WindowsCount",
     "ShellFlushRISCV64Entries", "ShellFlushX86_64LinuxCount", "ShellFlushX86_64MacOSCount",
     "ShellFlushX86_64WindowsCount",),
    ("ShellFlushARM64LinuxDispatch", "ShellFlushARM64MacOSDispatch", "ShellFlushARM64WindowsDispatch",
     "ShellFlushRISCV64Shift", "ShellFlushX86_64LinuxDispatch", "ShellFlushX86_64MacOSDispatch",
     "ShellFlushX86_64WindowsDispatch",),
    ("ShellFlushARM64LinuxEqual", "ShellFlushARM64MacOSEqual", "ShellFlushARM64WindowsEqual",
     "ShellFlushRISCV64Meta", "ShellFlushX86_64LinuxEqual", "ShellFlushX86_64MacOSEqual",
     "ShellFlushX86_64WindowsEqual",),
    ("ShellFlushRISCV64Release",),
    ("ShellFlushRISCV64ReportEvent",),
    ("ShellFlushRISCV64AfterMove",),
    ("ShellFlushRISCV64Moving",),
    ("ShellFlushRISCV64Dispatch",),
    ("ShellFlushRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ShellFlush" then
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
    if len(prior) != 7529:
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
        filename = f"ShellFlush{isa}Equal"
        platform = next((os for os in ("Linux", "MacOS", "Windows") if isa.endswith(os)), "")
        prefix = f"Libp2p.ShellFlush.{isa.removesuffix(platform)}" + ("." + platform if platform else "")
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
    with tempfile.TemporaryDirectory(prefix="shell-flush-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
