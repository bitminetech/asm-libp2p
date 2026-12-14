#!/usr/bin/env python3
"""Check the peer ID lookup Equal theorems against an independently pinned closure."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import stat
import subprocess
import tempfile

HERE = Path("verification/peer-find")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
COMPARISON = runpy.run_path(str(Path(__file__).resolve().parent.parent / "byte-comparison/check.py"))
LEAF = COMPARISON["LEAF"]
PRIOR_EXPECTED = "2016c230aabb0bd61bf60b302a787f6bad9b98fe"
PRIOR_CANDIDATE = "ee6acd8d5a2e90d4a45ddef3082ec57ede232a58"
# These six helper modules are absent from the expected tree. Their sources
# must match the prior submission, and they are staged only after the audit.
SUPPORT = (
    ("PeerConnsRISCV64Decode", "QEventRISCV64Decode"),
    ("PeerConnsRISCV64Steps", "QEventRISCV64Fetch"),
    ("PeerConnsRISCV64RAM", "QEventRISCV64Steps"),
)
CALLEES = (
    ("Models/ByteComparisonImages", "Models/ByteEqualityRISCV64", "Reference/ByteEquality",),
    ("Models/ByteComparisonRISCV64", "Models/ByteEqualityARM64", "Models/ByteEqualityRISCV64Contract",
     "Models/ByteEqualityX86_64", "Proofs/ByteEquality", "Proofs/ByteEqualityRISCV64Decode",
     "Reference/ByteComparison",),
    ("Models/ByteComparisonARM64", "Models/ByteComparisonX86_64", "Models/ByteEqualityARM64Contract",
     "Models/ByteEqualityX86_64Trace", "Proofs/ByteComparison", "Proofs/ByteComparisonRISCV64Decode",
     "Proofs/ByteEqualityARM64Steps", "Proofs/ByteEqualityRISCV64Fetch", "Proofs/ByteEqualityX86_64Steps",
     "Requirements/ByteEqualityRISCV64Equal",),
    ("Models/ByteEqualityX86_64Contract", "Proofs/ByteComparisonRISCV64Fetch", "Proofs/ByteEqualityARM64Guards",
     "Proofs/ByteEqualityARM64Loop", "Proofs/ByteEqualityRISCV64Branches", "Proofs/ByteEqualityRISCV64Memory",
     "Proofs/ByteEqualityRISCV64Scalar", "Requirements/ByteEqualityARM64Equal",),
    ("Proofs/ByteComparisonRISCV64Branches", "Proofs/ByteComparisonRISCV64Memory",
     "Proofs/ByteComparisonRISCV64Scalar", "Proofs/ByteEqualityARM64Setup", "Proofs/ByteEqualityRISCV64Retire",
     "Proofs/ByteEqualityX86_64Entry", "Requirements/ByteEqualityX86_64Equal",),
    ("Proofs/ByteComparisonRISCV64Retire", "Proofs/ByteEqualityARM64Finish",
     "Proofs/ByteEqualityRISCV64RegisterSteps", "Proofs/ByteEqualityX86_64Loop",),
    ("Proofs/ByteComparisonRISCV64Edges", "Proofs/ByteEqualityARM64Call", "Proofs/ByteEqualityRISCV64Boundary",
     "Proofs/ByteEqualityRISCV64Path", "Proofs/ByteEqualityX86_64Finish",),
    ("Proofs/ByteEqualityARM64Bounds", "Proofs/ByteEqualityRISCV64Locality", "Proofs/ByteEqualityRISCV64Trace",
     "Proofs/ByteEqualityX86_64Setup",),
    ("Proofs/ByteEqualityARM64Schedule", "Proofs/ByteEqualityRISCV64LocalTransfer",
     "Proofs/ByteEqualityX86_64Trace",),
    ("Proofs/ByteEqualityARM64Locality", "Proofs/ByteEqualityRISCV64LocalScalar",
     "Proofs/ByteEqualityX86_64Frame",),
    ("Proofs/ByteEqualityARM64Frame", "Proofs/ByteEqualityRISCV64LocalPath", "Proofs/ByteEqualityX86_64Data",),
    ("Proofs/ByteEqualityARM64Equal", "Proofs/ByteEqualityRISCV64FramedSteps",
     "Proofs/ByteEqualityRISCV64Schedule", "Proofs/ByteEqualityX86_64Call",
     "Proofs/ByteEqualityX86_64Locality",),
    ("Proofs/ByteComparisonARM64Run", "Proofs/ByteEqualityRISCV64Loop", "Proofs/ByteEqualityRISCV64SetupSteps",
     "Proofs/ByteEqualityX86_64Bounds", "Proofs/ByteEqualityX86_64Schedule",),
    ("Proofs/ByteComparisonARM64Steps", "Proofs/ByteEqualityRISCV64Repeat", "Proofs/ByteEqualityRISCV64Setup",
     "Proofs/ByteEqualityX86_64Equal",),
    ("Proofs/ByteComparisonARM64Prefix", "Proofs/ByteComparisonX86_64Steps",
     "Proofs/ByteEqualityRISCV64Finish",),
    ("Proofs/ByteComparisonARM64Frame", "Proofs/ByteComparisonARM64Guards",
     "Proofs/ByteComparisonX86_64Dispatch", "Proofs/ByteEqualityRISCV64Call",),
    ("Proofs/ByteComparisonARM64Finish", "Proofs/ByteComparisonX86_64Exit",
     "Proofs/ByteEqualityRISCV64Reference",),
    ("Proofs/ByteComparisonARM64Mismatch", "Proofs/ByteComparisonX86_64Link",
     "Proofs/ByteEqualityRISCV64Bounds",),
    ("Proofs/ByteComparisonARM64Memory", "Proofs/ByteComparisonX86_64Matched",
     "Proofs/ByteEqualityRISCV64Equal",),
    ("Proofs/ByteComparisonARM64Compose", "Proofs/ByteComparisonRISCV64Linked",
     "Proofs/ByteComparisonX86_64Unequal",),
    ("Proofs/ByteComparisonARM64Result", "Proofs/ByteComparisonRISCV64Frame",
     "Proofs/ByteComparisonRISCV64Reference", "Proofs/ByteComparisonX86_64ABI",),
    ("Proofs/ByteComparisonARM64Call", "Proofs/ByteComparisonRISCV64Boundary",
     "Proofs/ByteComparisonX86_64Invocation",),
    ("Proofs/ByteComparisonARM64Unequal", "Proofs/ByteComparisonRISCV64Locality",
     "Proofs/ByteComparisonRISCV64Registers", "Proofs/ByteComparisonX86_64Locality",),
    ("Proofs/ByteComparisonARM64Invocation", "Proofs/ByteComparisonRISCV64LocalRegisters",
     "Proofs/ByteComparisonX86_64Schedule",),
    ("Proofs/ByteComparisonARM64Locality", "Proofs/ByteComparisonARM64Public",
     "Proofs/ByteComparisonRISCV64LocalMemory", "Proofs/ByteComparisonX86_64Trace",),
    ("Proofs/ByteComparisonARM64Schedule", "Proofs/ByteComparisonRISCV64Descriptor",
     "Proofs/ByteComparisonRISCV64LocalPath", "Proofs/ByteComparisonRISCV64Prefix",
     "Proofs/ByteComparisonX86_64Public",),
    ("Proofs/ByteComparisonARM64Bounds", "Proofs/ByteComparisonRISCV64Dispatch",
     "Proofs/ByteComparisonRISCV64Events", "Proofs/ByteComparisonRISCV64Suffix",
     "Proofs/ByteComparisonX86_64Bounds",),
    ("Proofs/ByteComparisonARM64ABI", "Proofs/ByteComparisonRISCV64Guard", "Proofs/ByteComparisonRISCV64Saved",
     "Proofs/ByteComparisonX86_64Effects",),
    ("Proofs/ByteComparisonARM64Effects", "Proofs/ByteComparisonRISCV64Matched",
     "Proofs/ByteComparisonRISCV64Mismatch", "Requirements/ByteComparisonX86_64Equal",),
    ("Proofs/ByteComparisonRISCV64Unequal", "Proofs/ByteComparisonX86_64Equal",
     "Requirements/ByteComparisonARM64Equal",),
    ("Proofs/ByteComparisonARM64Equal", "Proofs/ByteComparisonRISCV64MemoryResult",),
    ("Proofs/ByteComparisonRISCV64Entry",),
    ("Proofs/ByteComparisonRISCV64Certified",),
    ("Proofs/ByteComparisonRISCV64Invocation",),
    ("Proofs/ByteComparisonRISCV64Schedule",),
    ("Proofs/ByteComparisonRISCV64Trace",),
    ("Requirements/ByteComparisonRISCV64Equal",),
    ("Proofs/ByteComparisonRISCV64Equal",),
)
EXPECTED = (
    ("Reference/PeerFind",),
    ("Models/PeerFind",),
    ("Models/PeerFindARM64", "Models/PeerFindRISCV64", "Models/PeerFindX86_64",),
    ("Requirements/PeerFindARM64Call", "Requirements/PeerFindRISCV64Call", "Requirements/PeerFindX86_64Call",),
    ("Models/PeerFindARM64Contract", "Models/PeerFindRISCV64Registers", "Models/PeerFindX86_64Schedule",),
    ("Models/PeerFindRISCV64Contract", "Models/PeerFindX86_64Layout", "Requirements/PeerFindARM64Boundary",),
    ("Models/PeerFindX86_64Lookup", "Requirements/PeerFindARM64Bounds", "Requirements/PeerFindRISCV64Equal",),
    ("Models/PeerFindX86_64Trace", "Requirements/PeerFindARM64Policy",),
    ("Requirements/PeerFindARM64Equal", "Requirements/PeerFindX86_64Boundary",),
    ("Requirements/PeerFindX86_64Equal",),
)
SUBMISSION = (
    ("PeerFind", "PeerFindARM64Call", "PeerFindRISCV64Decode", "PeerFindX86_64Call",),
    ("PeerFindARM64Steps", "PeerFindRISCV64Fetch", "PeerFindX86_64Blocks", "PeerFindX86_64Locality",),
    ("PeerFindARM64Locality", "PeerFindARM64Segments", "PeerFindARM64Stable", "PeerFindRISCV64Call",
     "PeerFindX86_64Control", "PeerFindX86_64Frame", "PeerFindX86_64Schedule", "PeerFindX86_64Steps",),
    ("PeerFindARM64Arguments", "PeerFindARM64Schedule", "PeerFindRISCV64Registers", "PeerFindX86_64Segments",),
    ("PeerFindARM64Control", "PeerFindARM64Retire", "PeerFindRISCV64Scalar", "PeerFindX86_64Descriptor",
     "PeerFindX86_64Spill",),
    ("PeerFindARM64Setup", "PeerFindRISCV64Control", "PeerFindRISCV64Load", "PeerFindRISCV64Store",
     "PeerFindX86_64Saved",),
    ("PeerFindARM64Layout", "PeerFindRISCV64Frame", "PeerFindX86_64Fields", "PeerFindX86_64Restore",),
    ("PeerFindARM64Entry", "PeerFindRISCV64Locality", "PeerFindRISCV64Observation", "PeerFindX86_64Entry",),
    ("PeerFindARM64Changes", "PeerFindRISCV64Path", "PeerFindX86_64Compare",),
    ("PeerFindARM64Invoke", "PeerFindRISCV64Schedule", "PeerFindX86_64Stage",),
    ("PeerFindARM64Compare", "PeerFindRISCV64Segment", "PeerFindX86_64Records",),
    ("PeerFindARM64Records", "PeerFindRISCV64Arithmetic", "PeerFindRISCV64Read", "PeerFindRISCV64Write",
     "PeerFindX86_64Checked",),
    ("PeerFindARM64Visit", "PeerFindRISCV64Advance", "PeerFindX86_64Attempt",),
    ("PeerFindARM64Loop", "PeerFindRISCV64Stack", "PeerFindX86_64Loop",),
    ("PeerFindARM64Spill", "PeerFindRISCV64Inputs", "PeerFindRISCV64Restore", "PeerFindRISCV64Save",
     "PeerFindX86_64RunLoop",),
    ("PeerFindARM64Load", "PeerFindARM64Saved", "PeerFindRISCV64Finish", "PeerFindRISCV64Pair",
     "PeerFindX86_64Loan",),
    ("PeerFindARM64Begin", "PeerFindARM64Restore", "PeerFindRISCV64Job", "PeerFindX86_64Begin",),
    ("PeerFindARM64Output", "PeerFindRISCV64Arguments", "PeerFindX86_64Serial",),
    ("PeerFindARM64Serial", "PeerFindRISCV64Grant", "PeerFindX86_64Public",),
    ("PeerFindARM64Areas", "PeerFindARM64Public", "PeerFindRISCV64Compare", "PeerFindX86_64Bounds",
     "PeerFindX86_64Concurrency",),
    ("PeerFindARM64Bounds", "PeerFindARM64Value", "PeerFindRISCV64Inspect", "PeerFindX86_64InnerBounds",),
    ("PeerFindARM64Post", "PeerFindRISCV64Loop", "PeerFindX86_64WrapperBounds",),
    ("PeerFindARM64Equal", "PeerFindRISCV64Header", "PeerFindX86_64Equal",),
    ("PeerFindRISCV64Serial",),
    ("PeerFindRISCV64Public",),
    ("PeerFindRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = COMPARISON["BASELINE"] + (
    "Models.PeerConnsRISCV64", "Models.QEventRISCV64", "Models.StreamHandleRISCV64",
    "Proofs.MplexHeaderRISCV64", "Proofs.ShellSizeARM64Steps", "Proofs.ShellAddressRISCV64Control",
    "Proofs.ShellPollSetRISCV64RAM", "Proofs.ShellSizeRISCV64RAM", "Proofs.ShellSizeRISCV64Steps",
    "Proofs.TopicTidyRISCV64Steps", "Reference.QEvent",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.PeerFind" then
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
    if len(prior) != 748:
        raise SystemExit("unexpected previously verified provider set")
    if git(args.trusted, "ls-tree", args.revision, *providers, *prior):
        raise SystemExit("candidate provider source exists in the reviewed checkout")
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", PRIOR_CANDIDATE, args.commit, "--", *prior])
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
            *mounts, image, "env", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin",
        ]

    # Lean resolves module prefixes through the first matching project directory.
    # Populate that directory with the reviewed prerequisites before the overlay.
    for area in ("Reference", "Models", "Requirements", "Proofs", "EthLib"):
        source = project_artifacts / area
        if source.is_dir():
            shutil.copytree(source, modules / area, ignore=shutil.ignore_patterns("ByteComparison*", "ByteEquality*"))
        else:
            (modules / area).mkdir(parents=True, exist_ok=True)
    module_path = f"{modules}:{baseline_path}"
    compiler = sandbox(module_path, "rw") + [str(lean), "--tstack=400000", "-DwarningAsError=true"]

    source_root = args.trusted / "lean"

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

    def compile_reviewed(module):
        run(compiler + [f"--root={source_root}", "-o", str(modules / f"{module}.olean"),
                        str(source_root / f"{module}.lean")])

    def layers(groups, compile_one):
        with ThreadPoolExecutor(max_workers=min(os.cpu_count() or 2, 4)) as workers:
            for group in groups:
                list(workers.map(compile_one, group))

    # These are trusted sources only. The two separate callee lanes still
    # replay and bind their proofs to every matching target independently.
    layers(CALLEES, compile_reviewed)
    layers(EXPECTED, compile_reviewed)
    expected_roots = [module.replace("/", ".") for group in EXPECTED for module in group]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for path in [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]:
        for pattern in ["PeerFind*.olean*", *(f"{name}.olean*" for name in prior)]:
            if list((path / "Proofs").glob(pattern)):
                raise SystemExit(f"unexpected provider artifact in expected closure: {pattern}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    run(reviewed + ["--run", str(import_audit), *expected_roots, "--forbidden",
                    *(f"Proofs.{name}" for name in prior)])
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
            "-DwarningAsError=true", f"--root={staged_source}", "-o", str(artifact), str(candidate),
        ])
        if set(emitted.iterdir()) != {artifact} or not stat.S_ISREG(artifact.lstat().st_mode):
            raise SystemExit(f"unexpected candidate artifact from {filename}")
        shutil.copyfile(artifact, modules / "Proofs" / artifact.name)

    layers(SUPPORT, compile_candidate)
    layers(SUBMISSION, compile_candidate)
    for isa in ARCHITECTURES:
        filename = f"PeerFind{isa}Equal"
        prefix = f"Libp2p.PeerFind.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        check = output(reviewed + [
            "--run", str(args.trusted / CHECKS / "lean/CheckARM64Equal.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements",
            f"Libp2p.ByteComparison.{isa}.equal", f"Libp2p.ByteEquality.{isa}.equal",
        ])
        print(next(line for line in check.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
        run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                        proof_module, theorem])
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
    with tempfile.TemporaryDirectory(prefix="peer-find-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
