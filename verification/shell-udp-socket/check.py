#!/usr/bin/env python3
"""Check the UDP socket constructor Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/shell-udp-socket")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64MacOS", "ARM64Windows", "X86_64MacOS", "X86_64Windows")
PRIOR_EXPECTED = "0bf3513cfa5e7a0c0ec0a83c67fceb425d9010e6"
PRIOR_CANDIDATE = "93c52aafef9f6662754dc5183fd5dfb9b68d830c"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("IdxAddARM64Steps", "IdxFindLayout", "IdxFindReference", "IdxFindX86_64Steps",
     "PeerEvictARM64Steps", "PeerEvictReference", "PeerEvictX86_64Steps", "PeerReleaseReference",
     "ShellFcntlARM64Steps", "ShellFcntlX86_64Effect", "ShellLayoutReference",
     "ShellNoConnresetARM64Steps", "ShellNoConnresetX86_64Effect", "ShellNonblockARM64Steps",
     "ShellNonblockX86_64Effect", "ShellPrepareARM64Steps", "ShellPrepareX86_64Effect",),
    ("IdxAddARM64Frame", "IdxFindBounds", "IdxFindX86_64Locality", "IdxFindX86_64Segments",
     "PeerEvictARM64Segments", "PeerEvictX86_64Segments", "SeenFindReference",
     "ShellFcntlARM64Segments", "ShellFcntlX86_64Segments", "ShellLayoutARM64Steps",
     "ShellNoConnresetARM64Segments", "ShellNoConnresetX86_64Segments", "ShellNonblockARM64Segments",
     "ShellNonblockX86_64Segments", "ShellPrepareARM64Segments", "ShellPrepareX86_64Segments",),
    ("IdxFindAccess", "IdxFindX86_64Loop", "IdxFindX86_64Schedule", "PeerReleaseARM64Steps",),
    ("IdxFindX86_64Bytes", "PeerReleaseARM64Frame", "PeerReleaseARM64Schedule", "SeenFindTransport",),
    ("IdxFindX86_64Traverse", "PeerReleaseARM64Loop",),
    ("IdxFindX86_64Call", "PeerReleaseARM64Call",),
    ("IdxFindX86_64Equal", "PeerReleaseARM64Equal",),
    ("PeerEvictARM64Memory", "PeerEvictX86_64Memory",),
    ("ShellFcntlARM64Memory", "ShellFcntlX86_64Memory", "ShellNoConnresetARM64Memory",
     "ShellNoConnresetX86_64Memory", "ShellNonblockARM64Memory", "ShellNonblockX86_64Send",),
    ("ShellFcntlARM64Send", "ShellFcntlX86_64Send", "ShellNoConnresetARM64Send",
     "ShellNoConnresetX86_64Send", "ShellNonblockARM64Send", "ShellNonblockX86_64Receive",),
    ("ShellFcntlARM64Receive", "ShellFcntlX86_64Receive", "ShellNoConnresetARM64Receive",
     "ShellNoConnresetX86_64Receive", "ShellNonblockARM64Receive", "ShellNonblockX86_64Equal",),
    ("ShellFcntlARM64Equal", "ShellFcntlX86_64Equal", "ShellNoConnresetARM64Equal",
     "ShellNoConnresetX86_64Equal", "ShellNonblockARM64Equal",),
    ("ShellPrepareARM64Memory", "ShellPrepareX86_64Memory",),
    ("ShellPrepareARM64Entry", "ShellPrepareX86_64Entry",),
    ("ShellPrepareARM64Control", "ShellPrepareX86_64Control",),
    ("ShellPrepareARM64First", "ShellPrepareX86_64First",),
    ("ShellPrepareARM64Second", "ShellPrepareX86_64Second",),
    ("ShellPrepareARM64Option", "ShellPrepareX86_64Option",),
    ("ShellPrepareARM64Exit", "ShellPrepareX86_64Exit",),
    ("ShellPrepareARM64Failure", "ShellPrepareX86_64Failure",),
    ("ShellPrepareARM64Store", "ShellPrepareX86_64Store",),
    ("ShellPrepareARM64Equal", "ShellPrepareX86_64Equal",),
)
EXPECTED = (
    ("Reference/Hash", "Reference/IdxAdd", "Reference/McArgs", "Reference/PeerRelease",
     "Reference/SeenArgs", "Reference/ShellFcntl", "Reference/ShellLayout",
     "Reference/ShellNoConnreset", "Reference/ShellNonblock",),
    ("Models/IdxAddARM64", "Models/PeerReleaseARM64", "Models/PeerReleaseX86_64",
     "Models/ShellFcntlARM64", "Models/ShellFcntlX86_64", "Models/ShellNoConnresetARM64",
     "Models/ShellNoConnresetX86_64", "Models/ShellNonblockARM64", "Models/ShellNonblockX86_64",
     "Reference/IdxFind", "Reference/PeerEvict", "Reference/ShellPrepare",),
    ("Models/IdxAddARM64Contract", "Models/IdxFindX86_64", "Models/PeerReleaseARM64Contract",
     "Models/PeerReleaseX86_64Contract", "Models/ShellPrepareARM64", "Models/ShellPrepareX86_64",
     "Reference/SeenFind", "Reference/ShellUdpSocket",),
    ("Models/IdxFindX86_64Contract", "Models/PeerEvictARM64", "Models/PeerEvictX86_64",
     "Models/ShellFcntlX86_64Contract", "Models/ShellNoConnresetX86_64Contract",
     "Models/ShellNonblockX86_64Contract", "Models/ShellUdpSocketARM64MacOS",
     "Models/ShellUdpSocketARM64Windows", "Models/ShellUdpSocketX86_64MacOS",
     "Models/ShellUdpSocketX86_64Windows", "Requirements/PeerReleaseARM64Equal",
     "Requirements/PeerReleaseX86_64Equal",),
    ("Models/PeerEvictARM64Contract", "Models/PeerEvictX86_64Contract", "Models/ShellFcntlARM64Run",
     "Models/ShellNoConnresetARM64Run", "Models/ShellNonblockARM64Run", "Models/ShellPrepareARM64Run",
     "Models/ShellPrepareX86_64Contract", "Models/ShellUdpSocketARM64MacOSRun",
     "Models/ShellUdpSocketARM64WindowsRun", "Models/ShellUdpSocketX86_64MacOSContract",
     "Models/ShellUdpSocketX86_64WindowsContract", "Requirements/IdxFindX86_64Equal",
     "Requirements/ShellFcntlX86_64Equal", "Requirements/ShellNoConnresetX86_64Equal",
     "Requirements/ShellNonblockX86_64Equal",),
    ("Models/ShellFcntlARM64Contract", "Models/ShellNoConnresetARM64Contract",
     "Models/ShellNonblockARM64Contract", "Models/ShellPrepareX86_64Trace",
     "Models/ShellUdpSocketX86_64MacOSBoundary", "Models/ShellUdpSocketX86_64WindowsBoundary",),
    ("Models/ShellPrepareARM64Contract", "Models/ShellUdpSocketARM64WindowsBoundary",
     "Models/ShellUdpSocketX86_64MacOSTrace", "Models/ShellUdpSocketX86_64WindowsTrace",
     "Requirements/ShellFcntlARM64Equal", "Requirements/ShellNoConnresetARM64Equal",
     "Requirements/ShellNonblockARM64Equal", "Requirements/ShellPrepareX86_64Equal",),
    ("Models/ShellPrepareARM64Trace", "Models/ShellUdpSocketARM64MacOSBoundary",
     "Models/ShellUdpSocketARM64WindowsTrace", "Requirements/ShellUdpSocketX86_64MacOSEqual",
     "Requirements/ShellUdpSocketX86_64WindowsEqual",),
    ("Models/ShellUdpSocketARM64MacOSTrace", "Requirements/ShellPrepareARM64Equal",
     "Requirements/ShellUdpSocketARM64WindowsEqual",),
    ("Requirements/ShellUdpSocketARM64MacOSEqual",),
)
SUBMISSION = (
    ("ShellUdpSocketARM64MacOSChild", "ShellUdpSocketARM64MacOSSteps",
     "ShellUdpSocketARM64WindowsSteps", "ShellUdpSocketX86_64MacOSChild",
     "ShellUdpSocketX86_64MacOSEffect", "ShellUdpSocketX86_64WindowsEffect",),
    ("ShellUdpSocketARM64MacOSSegments", "ShellUdpSocketARM64WindowsSegments",
     "ShellUdpSocketX86_64MacOSSegments", "ShellUdpSocketX86_64WindowsSegments",),
    ("ShellUdpSocketARM64MacOSMemory", "ShellUdpSocketARM64WindowsMemory",
     "ShellUdpSocketX86_64MacOSMemory", "ShellUdpSocketX86_64WindowsMemory",),
    ("ShellUdpSocketARM64MacOSEntry", "ShellUdpSocketARM64WindowsEntry",
     "ShellUdpSocketX86_64MacOSEntry", "ShellUdpSocketX86_64WindowsEntry",),
    ("ShellUdpSocketARM64MacOSNative", "ShellUdpSocketARM64WindowsNative",
     "ShellUdpSocketX86_64MacOSNative", "ShellUdpSocketX86_64WindowsNative",),
    ("ShellUdpSocketARM64MacOSLaunch", "ShellUdpSocketARM64WindowsLaunch",
     "ShellUdpSocketX86_64MacOSLaunch", "ShellUdpSocketX86_64WindowsLaunch",),
    ("ShellUdpSocketARM64MacOSOpen", "ShellUdpSocketARM64WindowsOpen",
     "ShellUdpSocketX86_64MacOSOpen", "ShellUdpSocketX86_64WindowsOpen",),
    ("ShellUdpSocketARM64MacOSRoute", "ShellUdpSocketARM64WindowsRoute",
     "ShellUdpSocketX86_64MacOSRoute", "ShellUdpSocketX86_64WindowsRoute",),
    ("ShellUdpSocketARM64MacOSCapture", "ShellUdpSocketARM64WindowsCapture",
     "ShellUdpSocketX86_64MacOSCapture", "ShellUdpSocketX86_64WindowsCapture",),
    ("ShellUdpSocketARM64MacOSExit", "ShellUdpSocketARM64WindowsExit",
     "ShellUdpSocketX86_64MacOSExit", "ShellUdpSocketX86_64WindowsExit",),
    ("ShellUdpSocketARM64MacOSDone", "ShellUdpSocketARM64WindowsDone",
     "ShellUdpSocketX86_64MacOSDone", "ShellUdpSocketX86_64WindowsDone",),
    ("ShellUdpSocketARM64MacOSConfigure", "ShellUdpSocketARM64WindowsConfigure",
     "ShellUdpSocketX86_64MacOSConfigure", "ShellUdpSocketX86_64WindowsConfigure",),
    ("ShellUdpSocketARM64MacOSEqual", "ShellUdpSocketARM64WindowsEqual",
     "ShellUdpSocketX86_64MacOSEqual", "ShellUdpSocketX86_64WindowsEqual",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.ShellUdpSocket" then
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
    if len(prior) != 7047:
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
        filename = f"ShellUdpSocket{isa}Equal"
        platform = "MacOS" if isa.endswith("MacOS") else "Windows"
        prefix = f"Libp2p.ShellUdpSocket.{isa.removesuffix(platform)}.{platform}"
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

    with ThreadPoolExecutor(max_workers=4) as workers:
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
    with tempfile.TemporaryDirectory(prefix="shell-udp-socket-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
