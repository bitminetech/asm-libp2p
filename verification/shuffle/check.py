#!/usr/bin/env python3
"""Check the Fisher-Yates peer shuffling Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/shuffle")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "8a9f64a89c2357659a9e20edfe2961f0ca901a6b"
PRIOR_CANDIDATE = "93ec5fe2b9405a1dffbcda23326843b5b581d068"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("RandomBelowNumber", "RandomBelowRISCV64Bits", "RandomBelowRISCV64Branch",
     "RandomBelowRISCV64Extra", "RandomBelowRISCV64Jal", "RandomBlockRISCV64Bits",
     "RandomBlockRISCV64Branch", "RandomBlockRISCV64Jal", "RandomBlockReference",),
    ("RandomBelowRISCV64Decode0", "RandomBelowRISCV64Decode1", "RandomBelowRISCV64Decode2",
     "RandomBlockPack", "RandomBlockRISCV64Decode0", "RandomBlockRISCV64Decode1",
     "RandomBlockRISCV64Decode2",),
    ("RandomBelowRISCV64Decode", "RandomBlockARM64Call", "RandomBlockMaterial",
     "RandomBlockRISCV64Call", "RandomBlockRISCV64Decode", "RandomBlockX86_64Call",),
    ("RandomBlockGeometry",),
    ("RandomBelowRISCV64Fetch", "RandomBlockARM64Grants", "RandomBlockBounds",
     "RandomBlockRISCV64Grants", "RandomBlockX86_64Grants",),
    ("RandomBelowARM64Fetch", "RandomBelowRISCV64Steps", "RandomBelowX86_64Fetch",
     "RandomBlockARM64Fetch", "RandomBlockARM64Strict", "RandomBlockLocals", "RandomBlockX86_64Steps",),
    ("RandomBelowARM64Steps", "RandomBelowGeometry", "RandomBelowRISCV64Round",
     "RandomBelowX86_64Steps", "RandomBlockARM64Steps", "RandomBlockRISCV64Fetch",
     "RandomBlockX86_64Prefix",),
    ("RandomBelowARM64Round", "RandomBelowFrame", "RandomBelowRISCV64Loop", "RandomBelowX86_64Round",
     "RandomBlockARM64Save", "RandomBlockRISCV64Permissions", "RandomBlockX86_64Jump",),
    ("RandomBelowARM64Loop", "RandomBelowStore", "RandomBelowX86_64Loop", "RandomBlockARM64Prefix",
     "RandomBlockRISCV64Save", "RandomBlockX86_64Tail",),
    ("RandomBlockARM64Jump", "RandomBlockRISCV64Part0", "RandomBlockRISCV64Part1",
     "RandomBlockRISCV64Part2", "RandomBlockX86_64Verified",),
    ("RandomBlockARM64Tail", "RandomBlockRISCV64Jump", "RandomBlockX86_64Equal",),
    ("RandomBelowX86_64Child", "RandomBlockARM64Verified", "RandomBlockRISCV64Tail",),
    ("RandomBelowX86_64Grants", "RandomBlockARM64Equal", "RandomBlockRISCV64Verified",),
    ("RandomBelowARM64Reads", "RandomBelowX86_64Start", "RandomBlockRISCV64Equal",),
    ("RandomBelowARM64Child", "RandomBelowRISCV64Reads", "RandomBelowX86_64Setup",),
    ("RandomBelowARM64Grants", "RandomBelowRISCV64Child", "RandomBelowX86_64Tail",),
    ("RandomBelowARM64Start", "RandomBelowRISCV64Grants", "RandomBelowX86_64Covered",),
    ("RandomBelowARM64Setup", "RandomBelowRISCV64Start", "RandomBelowX86_64Verified",),
    ("RandomBelowARM64Tail", "RandomBelowRISCV64Setup", "RandomBelowX86_64Equal",),
    ("RandomBelowARM64Covered", "RandomBelowRISCV64Tail",),
    ("RandomBelowARM64Verified", "RandomBelowRISCV64Covered",),
    ("RandomBelowARM64Equal", "RandomBelowRISCV64Verified",),
    ("RandomBelowRISCV64Equal",),
)
EXPECTED = (
    ("Models/MplexHeaderX86_64", "Models/VarintPutARM64", "Reference/RandomBlock",),
    ("Models/MplexHeaderARM64", "Models/RandomBlockPack", "Models/RandomBlockRISCV64",
     "Models/RandomBlockX86_64", "Reference/RandomBelow",),
    ("Models/RandomBelowARM64", "Models/RandomBelowRISCV64", "Models/RandomBelowX86_64",
     "Models/RandomBlockARM64", "Models/RandomBlockMaterial", "Models/RandomBlockRISCV64Call",
     "Models/RandomBlockX86_64Call", "Reference/Shuffle",),
    ("Models/RandomBlockARM64Call", "Models/RandomBlockGeometry", "Models/ShuffleARM64",
     "Models/ShuffleRISCV64", "Models/ShuffleX86_64",),
    ("Models/RandomBlockARM64Entry", "Models/RandomBlockBounds", "Models/RandomBlockRISCV64Entry",
     "Models/RandomBlockX86_64Entry",),
    ("Models/RandomBelowGeometry", "Models/RandomBlockARM64Trace", "Models/RandomBlockRISCV64Trace",
     "Models/RandomBlockX86_64Trace",),
    ("Models/RandomBelowBounds", "Models/ShuffleGeometry", "Requirements/RandomBlockARM64Equal",
     "Requirements/RandomBlockRISCV64Equal", "Requirements/RandomBlockX86_64Equal",),
    ("Models/RandomBelowARM64Trace", "Models/RandomBelowRISCV64Trace",
     "Models/RandomBelowX86_64Trace", "Models/ShuffleBounds",),
    ("Models/RandomBelowARM64Entry", "Models/RandomBelowRISCV64Entry",
     "Models/RandomBelowX86_64Entry",),
    ("Requirements/RandomBelowARM64Equal", "Requirements/RandomBelowRISCV64Equal",
     "Requirements/RandomBelowX86_64Equal",),
    ("Models/ShuffleARM64Trace", "Models/ShuffleRISCV64Trace", "Models/ShuffleX86_64Trace",),
    ("Models/ShuffleARM64Entry", "Models/ShuffleRISCV64Entry", "Models/ShuffleX86_64Entry",),
    ("Models/ShuffleARM64Call", "Models/ShuffleRISCV64Call", "Models/ShuffleX86_64Call",),
    ("Models/ShuffleARM64Loop", "Models/ShuffleRISCV64Loop", "Models/ShuffleX86_64Loop",),
    ("Requirements/ShuffleARM64Equal", "Requirements/ShuffleRISCV64Equal",
     "Requirements/ShuffleX86_64Equal",),
)
SUBMISSION = (
    ("ShuffleARM64Fetch", "ShuffleARM64Unique", "ShuffleARM64Writes", "ShuffleOrder",
     "ShuffleRISCV64Bits", "ShuffleRISCV64Branch", "ShuffleRISCV64Jal", "ShuffleRISCV64Unique",
     "ShuffleRISCV64Writes", "ShuffleX86_64Fetch", "ShuffleX86_64Unique",),
    ("ShuffleARM64Block", "ShuffleDisclosure", "ShuffleGeometry", "ShuffleRISCV64Block",
     "ShuffleRISCV64Decode0", "ShuffleRISCV64Decode1", "ShuffleRISCV64Decode2",
     "ShuffleRISCV64Decode3", "ShuffleX86_64Child",),
    ("ShuffleARM64Child", "ShuffleRISCV64Child", "ShuffleRISCV64Decode", "ShuffleSwap",),
    ("ShuffleRISCV64Fetch", "ShuffleRound",),
    ("ShufflePass",),
    ("ShuffleARM64Grants", "ShuffleAccess", "ShuffleRISCV64Grants", "ShuffleX86_64Grants",),
    ("ShuffleARM64Invoke", "ShuffleRISCV64Invoke", "ShuffleStack", "ShuffleX86_64Invoke",),
    ("ShuffleARM64Steps", "ShuffleRISCV64Steps", "ShuffleX86_64Steps",),
    ("ShuffleARM64Test", "ShuffleRISCV64Test", "ShuffleX86_64Test",),
    ("ShuffleARM64Load", "ShuffleRISCV64Load", "ShuffleX86_64Load",),
    ("ShuffleARM64Swap", "ShuffleRISCV64Swap", "ShuffleX86_64Swap",),
    ("ShuffleARM64Prepare", "ShuffleRISCV64Prepare", "ShuffleX86_64Prepare",),
    ("ShuffleARM64Go", "ShuffleRISCV64Go", "ShuffleX86_64Go",),
    ("ShuffleARM64Inv", "ShuffleRISCV64Inv", "ShuffleX86_64Inv",),
    ("ShuffleARM64Draw", "ShuffleRISCV64Draw", "ShuffleX86_64Draw",),
    ("ShuffleARM64Pair", "ShuffleRISCV64Pair", "ShuffleX86_64Pair",),
    ("ShuffleARM64Loop", "ShuffleRISCV64Loop", "ShuffleX86_64Loop",),
    ("ShuffleARM64Reserve", "ShuffleRISCV64Reserve", "ShuffleX86_64Reserve",),
    ("ShuffleARM64Begin", "ShuffleRISCV64Begin", "ShuffleX86_64Begin",),
    ("ShuffleARM64Start", "ShuffleRISCV64Start", "ShuffleX86_64Start",),
    ("ShuffleARM64Finish", "ShuffleRISCV64Finish", "ShuffleX86_64Finish",),
    ("ShuffleARM64Verified", "ShuffleRISCV64Verified", "ShuffleX86_64Verified",),
    ("ShuffleARM64Covered", "ShuffleRISCV64Covered", "ShuffleX86_64Covered",),
    ("ShuffleARM64Equal", "ShuffleRISCV64Equal", "ShuffleX86_64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.Shuffle" then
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
    if len(prior) != 10128:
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
        filename = f"Shuffle{isa}Equal"
        prefix = f"Libp2p.Shuffle.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="shuffle-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
