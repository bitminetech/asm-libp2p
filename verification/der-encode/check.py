#!/usr/bin/env python3
"""Check the DER signature encoding Equal theorems against an independently pinned closure."""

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

HERE = Path("verification/der-encode")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PRIOR_EXPECTED = "898a64c7d66e8cb26d6c0d08c395954815226b79"
PRIOR_CANDIDATE = "b5b561c062b748001996c652ac13d82b6864bc26"
# Load proof support only after the independent import audit and byte export.
SUPPORT = (
    ("DerIntRISCV64LinuxRAM", "DerIntReference", "DerIntX86_64Fetch",),
    ("DerIntBaseline", "DerIntRISCV64Decode", "DerIntRISCV64StableRAM", "DerIntX86_64Steps",),
    ("DerIntARM64Steps", "DerIntRISCV64WordRAM", "DerIntX86_64Blocks",),
    ("DerIntARM64Memory", "DerIntRISCV64Steps", "DerIntX86_64Scan",),
    ("DerIntARM64Scan", "DerIntRISCV64Scan", "DerIntX86_64Memory",),
    ("DerIntARM64Header", "DerIntRISCV64Memory", "DerIntX86_64Header",),
    ("DerIntARM64Copy", "DerIntRISCV64Header", "DerIntX86_64Copy",),
    ("DerIntARM64Output", "DerIntARM64Trace", "DerIntRISCV64Copy", "DerIntX86_64Output",
     "DerIntX86_64Trace",),
    ("DerIntARM64", "DerIntRISCV64Output", "DerIntRISCV64Trace", "DerIntX86_64",),
    ("DerIntARM64Equal", "DerIntRISCV64", "DerIntX86_64Equal",),
    ("DerIntRISCV64Equal",),
)
EXPECTED = (
    ("Models/DerIntContract", "Models/DerIntRISCV64LinuxRAM", "Reference/DerEncode", "Reference/DerInt",),
    ("Models/DerIntRISCV64StableRAM", "Requirements/DerIntBaseline",),
    ("Models/DerIntARM64", "Models/DerIntRISCV64WordRAM", "Models/DerIntX86_64",
     "Requirements/DerEncodeBaseline",),
    ("Models/DerIntRISCV64", "Requirements/DerEncodeLinked", "Requirements/DerIntARM64Baseline",
     "Requirements/DerIntX86_64Baseline",),
    ("Models/DerEncodeARM64", "Models/DerEncodeRISCV64", "Models/DerEncodeX86_64",
     "Requirements/DerIntARM64Equal", "Requirements/DerIntRISCV64Baseline",
     "Requirements/DerIntX86_64Equal",),
    ("Requirements/DerEncodeARM64Baseline", "Requirements/DerEncodeRISCV64Baseline",
     "Requirements/DerEncodeX86_64Baseline", "Requirements/DerIntRISCV64Equal",),
    ("Requirements/DerEncodeARM64Equal", "Requirements/DerEncodeRISCV64Equal",
     "Requirements/DerEncodeX86_64Equal",),
)
SUBMISSION = (
    ("DerEncodeARM64Execution", "DerEncodeBaseline", "DerEncodeRISCV64Decode", "DerEncodeReference",
     "DerEncodeX86_64Execution",),
    ("DerEncodeARM64Steps", "DerEncodeGeometry", "DerEncodeRISCV64Execution", "DerEncodeX86_64Memory",
     "DerEncodeX86_64Steps",),
    ("DerEncodeARM64Memory", "DerEncodeRISCV64Lift", "DerEncodeRISCV64Scalar", "DerEncodeX86_64Call",),
    ("DerEncodeARM64Call", "DerEncodeARM64Prologue", "DerEncodeRISCV64Memory", "DerEncodeX86_64Prologue",),
    ("DerEncodeARM64Integer", "DerEncodeRISCV64State", "DerEncodeX86_64Integer",),
    ("DerEncodeARM64First", "DerEncodeRISCV64RAM", "DerEncodeRISCV64Translation", "DerEncodeX86_64Middle",),
    ("DerEncodeARM64Middle", "DerEncodeRISCV64Prologue", "DerEncodeX86_64Second",),
    ("DerEncodeARM64Second", "DerEncodeARM64Trace", "DerEncodeRISCV64Call", "DerEncodeX86_64Finish",
     "DerEncodeX86_64Parts",),
    ("DerEncodeARM64Finish", "DerEncodeARM64Frame", "DerEncodeARM64Parts", "DerEncodeRISCV64Integer",
     "DerEncodeX86_64Ready",),
    ("DerEncodeARM64Ready", "DerEncodeRISCV64Presence", "DerEncodeX86_64Frame", "DerEncodeX86_64Result",
     "DerEncodeX86_64Trace",),
    ("DerEncodeARM64Result", "DerEncodeRISCV64Middle", "DerEncodeX86_64",),
    ("DerEncodeARM64", "DerEncodeRISCV64Finish", "DerEncodeRISCV64Parts", "DerEncodeX86_64Equal",),
    ("DerEncodeARM64Equal", "DerEncodeRISCV64Result", "DerEncodeRISCV64Trace",),
    ("DerEncodeRISCV64",),
    ("DerEncodeRISCV64Equal",),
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
    if additional.contains module.toString || module.toString.startsWith "Proofs.DerEncode" then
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
    if len(prior) != 2197:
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
        for pattern in ["DerEncode*.olean*", *(f"{name}.olean*" for name in prior)]:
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
        filename = f"DerEncode{isa}Equal"
        prefix = f"Libp2p.DerEncode.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        check = output(reviewed + [
            "--run", str(args.trusted / CHECKS / "lean/CheckARM64Equal.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements", f"Libp2p.DerInt.{isa}.equal",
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
    with tempfile.TemporaryDirectory(prefix="der-encode-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
