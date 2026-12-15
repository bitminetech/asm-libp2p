#!/usr/bin/env python3
"""Check the DER signature decoding Equal theorems against an independently pinned closure."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from hashlib import sha256
import os
from pathlib import Path
import re
import runpy
import shutil
import stat
import subprocess
import tempfile

HERE = Path("verification/der-decode")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "e1577b40ee168d8c015069b927d3456d54751561"
PRIOR_CANDIDATE = "daf568714453ba85ee6a80b7753a26930267473b"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("DerGetARM64Steps", "DerGetX86_64Fetch", "DerIntRISCV64LinuxRAM", "DerIntReference",),
    ("DerGetRISCV64Decode", "DerGetReference", "DerGetX86_64Steps", "DerIntRISCV64StableRAM",),
    ("DerGetBaseline", "DerIntRISCV64WordRAM",),
    ("DerGetARM64Memory", "DerGetControl", "DerGetRISCV64Scalar", "DerGetX86_64Memory",),
    ("DerGetARM64Prefix", "DerGetRISCV64Access", "DerGetX86_64Prefix",),
    ("DerGetARM64Body", "DerGetRISCV64Core", "DerGetX86_64Blocks",),
    ("DerGetARM64Return", "DerGetARM64Setup", "DerGetRISCV64Memory", "DerGetRISCV64Values",
     "DerGetX86_64Body",),
    ("DerGetARM64Trace", "DerGetRISCV64Prefix", "DerGetRISCV64Setup", "DerGetX86_64Return",
     "DerGetX86_64Setup",),
    ("DerGetARM64Witness", "DerGetRISCV64Loops", "DerGetX86_64Trace",),
    ("DerGetARM64", "DerGetRISCV64Trace", "DerGetX86_64Witness",),
    ("DerGetARM64Equal", "DerGetRISCV64Return", "DerGetX86_64",),
    ("DerGetRISCV64Witness", "DerGetX86_64Equal",),
    ("DerGetRISCV64Output",),
    ("DerGetRISCV64",),
    ("DerGetRISCV64Equal",),
)
EXPECTED = (
    ("Models/DerIntContract", "Models/DerIntRISCV64LinuxRAM", "Reference/DerInt",),
    ("Models/DerIntRISCV64StableRAM", "Reference/DerGet", "Requirements/DerIntBaseline",),
    ("Models/DerIntARM64", "Models/DerIntRISCV64WordRAM", "Models/DerIntX86_64", "Reference/DerDecode",
     "Requirements/DerGet",),
    ("Models/DerIntRISCV64", "Requirements/DerDecodeReference", "Requirements/DerGetBaseline",
     "Requirements/DerIntARM64Baseline", "Requirements/DerIntX86_64Baseline",),
    ("Models/DerGetARM64", "Models/DerGetRISCV64", "Models/DerGetX86_64", "Requirements/DerDecodeLinked",
     "Requirements/DerIntARM64Equal", "Requirements/DerIntRISCV64Baseline",
     "Requirements/DerIntX86_64Equal",),
    ("Models/DerDecodeARM64", "Models/DerDecodeRISCV64", "Models/DerDecodeX86_64",
     "Requirements/DerDecodeBaseline", "Requirements/DerGetARM64Baseline",
     "Requirements/DerGetRISCV64Baseline", "Requirements/DerGetX86_64Baseline",
     "Requirements/DerIntRISCV64Equal",),
    ("Requirements/DerDecodeARM64Baseline", "Requirements/DerDecodeRISCV64Baseline",
     "Requirements/DerDecodeX86_64Baseline", "Requirements/DerGetARM64Equal",
     "Requirements/DerGetRISCV64Equal", "Requirements/DerGetX86_64Equal",),
    ("Requirements/DerDecodeARM64Equal", "Requirements/DerDecodeRISCV64Equal",
     "Requirements/DerDecodeX86_64Equal",),
)
SUBMISSION = (
    ("DerDecodeARM64Execution", "DerDecodeComposition", "DerDecodeLinked", "DerDecodeRISCV64Decode",
     "DerDecodeRISCV64Resolved", "DerDecodeReference", "DerDecodeX86_64Execution",),
    ("DerDecodeARM64Integer", "DerDecodeRISCV64Call", "DerDecodeX86_64Call",),
    ("DerDecodeARM64Call", "DerDecodeRISCV64Geometry", "DerDecodeX86_64Integer",),
    ("DerDecodeARM64Borrow", "DerDecodeRISCV64State", "DerDecodeX86_64Borrow", "DerDecodeX86_64Steps",),
    ("DerDecodeARM64Nested", "DerDecodeRISCV64Borrow", "DerDecodeX86_64Blocks", "DerDecodeX86_64Nested",),
    ("DerDecodeARM64Steps", "DerDecodeRISCV64Nested", "DerDecodeX86_64Capacity",),
    ("DerDecodeARM64Memory", "DerDecodeRISCV64Scalar", "DerDecodeX86_64Memory", "DerDecodeX86_64Sizing",),
    ("DerDecodeARM64Prologue", "DerDecodeRISCV64Memory", "DerDecodeX86_64Header",),
    ("DerDecodeARM64Setup", "DerDecodeARM64Sizing", "DerDecodeRISCV64Blocks", "DerDecodeX86_64Setup",),
    ("DerDecodeARM64Header", "DerDecodeRISCV64Stack", "DerDecodeX86_64Results", "DerDecodeX86_64Return",),
    ("DerDecodeARM64Sequence", "DerDecodeRISCV64Capacity", "DerDecodeX86_64Second",),
    ("DerDecodeARM64FirstCall", "DerDecodeRISCV64Finish", "DerDecodeX86_64Formula",),
    ("DerDecodeARM64Resume", "DerDecodeRISCV64Header", "DerDecodeX86_64Sites",),
    ("DerDecodeARM64ExactFrame", "DerDecodeARM64SecondCall", "DerDecodeRISCV64Setup", "DerDecodeX86_64Path",),
    ("DerDecodeARM64Return", "DerDecodeRISCV64Publication", "DerDecodeX86_64Publication",),
    ("DerDecodeARM64Reject", "DerDecodeARM64Results", "DerDecodeRISCV64Formula",
     "DerDecodeX86_64FirstReturn",),
    ("DerDecodeARM64TraceSites", "DerDecodeRISCV64Path", "DerDecodeX86_64Obligations",),
    ("DerDecodeARM64Publication", "DerDecodeRISCV64Sites", "DerDecodeX86_64Footprint",),
    ("DerDecodeARM64FirstReturn", "DerDecodeRISCV64Output", "DerDecodeX86_64",),
    ("DerDecodeARM64Obligations", "DerDecodeRISCV64FirstReturn", "DerDecodeX86_64Equal",),
    ("DerDecodeARM64Footprint", "DerDecodeRISCV64Obligations",),
    ("DerDecodeARM64", "DerDecodeRISCV64Footprint",),
    ("DerDecodeARM64Equal", "DerDecodeRISCV64",),
    ("DerDecodeRISCV64Equal",),
)
PROVIDERS = tuple(name for group in SUBMISSION for name in group)
BASELINE = (
    "+X86.Effects", "+X86.Theorems", "+Arm64.Trusted.ISA.Semantics",
    "+LeanRV64D.Fetch", "+LeanRV64D.InstsEnd", "+LeanRV64D.VmemUtils",
    "Proofs.Baseline",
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.DerDecode" then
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
    if len(prior) != 2292:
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
            *mounts, image, "env", f"LEAN_PATH={lean_path}", f"PATH={lean.parent}:/usr/bin:/bin", "LEAN_NUM_THREADS=2",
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

    reference_root = args.trusted / "verification/der-int/lean/Imports"
    pinned = json.loads((reference_root / "ethlib.lock.json").read_text())
    if pinned["commit"] != "c8ebfeda63e6603abb6e4db4531f2888bc6b49ec":
        raise SystemExit("unexpected EthLib revision")
    for name in ("EthLib/Base/ByteOrder", "EthLib/Serialization/Der"):
        filename = name + ".lean"
        source = reference_root / filename
        if sha256(source.read_bytes()).hexdigest() != pinned["sha256"][filename]:
            raise SystemExit(f"changed pinned EthLib source {filename}")
        artifact = modules / (name + ".olean")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        run(compiler + [f"--root={reference_root}", "-o", str(artifact), str(source)])
    print("ETHLIB SOURCE PASS", pinned["commit"], flush=True)

    layers(EXPECTED, compile_reviewed)
    expected_roots = [module.replace("/", ".") for group in EXPECTED for module in group]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for path in [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]:
        for pattern in ["DerDecode*.olean*", *(f"{name}.olean*" for name in prior)]:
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
            "-DwarningAsError=true", f"--root={staged_source}", "-o", str(artifact), str(candidate),
        ])
        if set(emitted.iterdir()) != {artifact} or not stat.S_ISREG(artifact.lstat().st_mode):
            raise SystemExit(f"unexpected candidate artifact from {filename}")
        shutil.copyfile(artifact, modules / "Proofs" / artifact.name)

    layers(SUPPORT, compile_candidate)
    layers(SUBMISSION, compile_candidate)

    def check_isa(isa):
        filename = f"DerDecode{isa}Equal"
        prefix = f"Libp2p.DerDecode.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        check = output(reviewed + [
            "--run", str(args.trusted / CHECKS / "lean/CheckARM64Equal.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements", f"Libp2p.DerGet.{isa}.equal",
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
    with tempfile.TemporaryDirectory(prefix="der-decode-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
