#!/usr/bin/env python3
"""Check the shell initialization and Winsock ownership Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/shell-init")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64POSIX", "ARM64Windows", "X86_64POSIX", "X86_64Windows", "RISCV64")
PRIOR_EXPECTED = "160e9ecfc1dfcad184b16b8b19ced555e8f81ad6"
PRIOR_CANDIDATE = "d0ff6e92dff7c1c3531a133f8938891b699d8ea1"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("IdxAddARM64Steps", "IdxFindLayout", "IdxFindReference", "IdxFindX86_64Steps",
     "KeepOutboundRISCV64Decode", "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps",
     "PeerReleaseReference", "QEventRISCV64Decode", "QEventRISCV64Interleavings",
     "QStreamOfRISCV64Decode", "QStreamOfRISCV64Interleavings", "ShellConnEventReference",
     "ShellLayoutRISCV64Decode", "ShellLayoutRISCV64Interleavings", "ShellLayoutReference",
     "ShellLayoutX86_64Steps", "ShellWsaStartARM64Steps", "ShellWsaStartX86_64Effect",),
    ("IdxAddARM64Frame", "IdxFindBounds", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "KeepOutboundRISCV64Fetch", "PeerEvictARM64Segments", "PeerEvictX86_64Segments",
     "QEventRISCV64Fetch", "QStreamOfRISCV64Fetch", "SeenFindReference", "ShellLayoutARM64Steps",
     "ShellLayoutRISCV64Fetch", "ShellLayoutRISCV64Steps", "ShellLayoutX86_64",
     "ShellLayoutX86_64Concurrency", "ShellWsaStartARM64Segments", "ShellWsaStartX86_64Segments",),
    ("IdxFindAccess", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "PeerReleaseARM64Steps",
     "QEventRISCV64Boundary", "QEventRISCV64Steps", "QStreamOfRISCV64Boundary",
     "QStreamOfRISCV64Steps", "ShellLayoutARM64", "ShellLayoutARM64Concurrency",
     "ShellLayoutRISCV64RAM", "ShellLayoutX86_64Equal",),
    ("IdxFindX86_64Bytes", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule",
     "QEventRISCV64Support", "QStreamOfRISCV64Support", "SeenFindTransport", "ShellLayoutARM64Equal",
     "ShellLayoutRISCV64Scalar",),
    ("IdxFindX86_64Traverse", "KeepOutboundRISCV64Boundary", "PeerReleaseARM64Loop",
     "ShellLayoutRISCV64Boundary",),
    ("IdxFindX86_64Call", "KeepOutboundRISCV64Scalar", "PeerReleaseARM64Call",
     "ShellLayoutRISCV64Locality",),
    ("IdxFindX86_64Equal", "KeepOutboundRISCV64Steps", "PeerReleaseARM64Equal",
     "ShellLayoutRISCV64Path",),
    ("KeepOutboundRISCV64Access", "PeerEvictARM64Memory", "PeerEvictX86_64Memory",
     "ShellLayoutRISCV64Equal",),
    ("KeepOutboundRISCV64Memory", "ShellWsaStartARM64Memory", "ShellWsaStartX86_64Send",),
    ("KeepOutboundRISCV64BranchOps", "ShellWsaStartARM64Send", "ShellWsaStartX86_64Receive",),
    ("ShellWsaStartARM64Receive", "ShellWsaStartX86_64Equal",),
    ("ShellWsaStartARM64Equal",),
)
EXPECTED = (
    ("Models/MuxRstRISCV64", "Models/QStreamOfRISCV64", "Models/ShellInitRISCV64",
     "Models/ShellLayoutX86_64", "Reference/Hash", "Reference/IdxAdd", "Reference/KeepOutbound",
     "Reference/McArgs", "Reference/PeerRelease", "Reference/QStreamBind", "Reference/SeenArgs",
     "Reference/ShellConnEvent", "Reference/ShellLayout", "Reference/ShellWsaStart",),
    ("Models/IdxAddARM64", "Models/MuxRstRISCV64RAM", "Models/PeerReleaseARM64",
     "Models/PeerReleaseX86_64", "Models/ShellLayoutRISCV64Call", "Models/ShellWsaStartARM64",
     "Models/ShellWsaStartX86_64", "Reference/IdxFind", "Reference/PeerEvict", "Reference/QStreamOf",
     "Reference/ShellInit", "Requirements/ShellLayoutARM64", "Requirements/ShellLayoutX86_64",),
    ("Models/IdxAddARM64Contract", "Models/IdxFindX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/ShellInitARM64POSIX", "Models/ShellInitARM64Windows",
     "Models/ShellInitX86_64POSIX", "Models/ShellInitX86_64Windows",
     "Models/ShellLayoutRISCV64Schedule", "Reference/SeenFind", "Requirements/KeepOutboundRISCV64",
     "Requirements/QStreamOfRISCV64", "Requirements/ShellLayoutARM64Equal",
     "Requirements/ShellLayoutX86_64Equal",),
    ("Models/IdxFindX86_64Contract", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/QStreamOfRISCV64Schedule", "Models/ShellInitX86_64POSIXContract",
     "Models/ShellInitX86_64WindowsContract", "Models/ShellWsaStartX86_64Contract",
     "Requirements/PeerReleaseARM64Equal", "Requirements/PeerReleaseX86_64Equal",
     "Requirements/ShellLayoutRISCV64Equal",),
    ("Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract",
     "Models/ShellInitARM64POSIXRun", "Models/ShellInitARM64WindowsRun",
     "Models/ShellInitRISCV64Contract", "Models/ShellInitX86_64POSIXBoundary",
     "Models/ShellInitX86_64WindowsBoundary", "Models/ShellWsaStartARM64Run",
     "Requirements/IdxFindX86_64Equal", "Requirements/ShellWsaStartX86_64Equal",),
    ("Models/ShellInitARM64POSIXBoundary", "Models/ShellInitRISCV64Schedule",
     "Models/ShellInitX86_64POSIXTrace", "Models/ShellInitX86_64WindowsTrace",
     "Models/ShellWsaStartARM64Contract",),
    ("Models/ShellInitARM64POSIXTrace", "Models/ShellInitARM64WindowsBoundary",
     "Models/ShellInitRISCV64Trace", "Models/ShellInitX86_64WindowsPlatform",
     "Requirements/ShellInitX86_64POSIXEqual", "Requirements/ShellWsaStartARM64Equal",),
    ("Models/ShellInitARM64WindowsTrace", "Requirements/ShellInitARM64POSIXEqual",
     "Requirements/ShellInitRISCV64Equal", "Requirements/ShellInitX86_64WindowsEqual",),
    ("Models/ShellInitARM64WindowsPlatform",),
    ("Requirements/ShellInitARM64WindowsEqual",),
)
SUBMISSION = (
    ("ShellInitARM64POSIXSteps", "ShellInitARM64WindowsSteps", "ShellInitBounds",
     "ShellInitRISCV64Decode", "ShellInitRISCV64Interleavings", "ShellInitX86_64POSIXEffect",
     "ShellInitX86_64WindowsEffect",),
    ("ShellInitARM64POSIXSegments", "ShellInitARM64WindowsSegments", "ShellInitRISCV64Fetch",
     "ShellInitRISCV64Steps", "ShellInitX86_64POSIXSegments", "ShellInitX86_64WindowsSegments",),
    ("ShellInitARM64POSIXMemory", "ShellInitARM64WindowsMemory", "ShellInitRISCV64RAM",
     "ShellInitX86_64POSIXMemory", "ShellInitX86_64WindowsMemory",),
    ("ShellInitARM64POSIXLoops", "ShellInitARM64WindowsLoops", "ShellInitRISCV64Boundary",
     "ShellInitX86_64POSIXLoops", "ShellInitX86_64WindowsLoops",),
    ("ShellInitARM64POSIXEnter", "ShellInitARM64POSIXFixed", "ShellInitARM64WindowsEnter",
     "ShellInitARM64WindowsFixed", "ShellInitRISCV64Locality", "ShellInitX86_64POSIXEnter",
     "ShellInitX86_64POSIXFixed", "ShellInitX86_64WindowsEnter", "ShellInitX86_64WindowsFixed",),
    ("ShellInitARM64POSIXCall", "ShellInitARM64WindowsCall", "ShellInitRISCV64Path",
     "ShellInitX86_64POSIXCall", "ShellInitX86_64WindowsCall",),
    ("ShellInitARM64POSIXCache", "ShellInitARM64WindowsCache", "ShellInitRISCV64Observations",
     "ShellInitRISCV64Scalar", "ShellInitX86_64POSIXCache", "ShellInitX86_64WindowsCache",),
    ("ShellInitARM64POSIXBack", "ShellInitARM64WindowsBack", "ShellInitRISCV64Branches",
     "ShellInitRISCV64Ops", "ShellInitRISCV64Store", "ShellInitX86_64POSIXBack",
     "ShellInitX86_64WindowsBack",),
    ("ShellInitARM64POSIXBranch", "ShellInitARM64WindowsBranch", "ShellInitRISCV64Return",
     "ShellInitX86_64POSIXBranch", "ShellInitX86_64WindowsBranch",),
    ("ShellInitARM64POSIXLeave", "ShellInitARM64WindowsLeave", "ShellInitRISCV64Control",
     "ShellInitX86_64POSIXLeave", "ShellInitX86_64WindowsLeave",),
    ("ShellInitARM64POSIXFill", "ShellInitARM64WindowsFill", "ShellInitRISCV64Memory",
     "ShellInitX86_64POSIXFill", "ShellInitX86_64WindowsFill",),
    ("ShellInitARM64POSIXCommon", "ShellInitARM64WindowsPlatform", "ShellInitRISCV64Beginfill",
     "ShellInitRISCV64Cache", "ShellInitRISCV64Enter", "ShellInitRISCV64Fixed",
     "ShellInitRISCV64Leave", "ShellInitRISCV64Ready", "ShellInitRISCV64Record",
     "ShellInitRISCV64Reject", "ShellInitRISCV64Short", "ShellInitRISCV64Slot",
     "ShellInitX86_64POSIXCommon", "ShellInitX86_64WindowsPlatform",),
    ("ShellInitARM64POSIXEqual", "ShellInitARM64WindowsCommon", "ShellInitRISCV64Call",
     "ShellInitRISCV64RecordLoop", "ShellInitRISCV64SlotLoop", "ShellInitX86_64POSIXEqual",
     "ShellInitX86_64WindowsCommon",),
    ("ShellInitARM64WindowsStartup", "ShellInitRISCV64Fill", "ShellInitX86_64WindowsStartup",),
    ("ShellInitARM64WindowsEqual", "ShellInitRISCV64Equal", "ShellInitX86_64WindowsEqual",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ShellInit" then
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
    if len(prior) != 7304:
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
        filename = f"ShellInit{isa}Equal"
        platform = next((os for os in ("POSIX", "Windows") if isa.endswith(os)), "")
        prefix = f"Libp2p.ShellInit.{isa.removesuffix(platform)}" + ("." + platform if platform else "")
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
    with tempfile.TemporaryDirectory(prefix="shell-init-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
