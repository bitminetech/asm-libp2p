#!/usr/bin/env python3
"""Check the Noise output reservation Equal theorems against an independently pinned closure."""

import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import stat
import subprocess
import tempfile

HERE = Path("verification/noise-out")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = (
    "NoiseOutARM64Steps",
    "NoiseOutARM64Path",
    "NoiseOutARM64",
    "NoiseOutARM64Concurrency",
    "NoiseOutARM64Equal",
    "NoiseOutX86_64Steps",
    "NoiseOutX86_64Path",
    "NoiseOutX86_64Concurrency",
    "NoiseOutX86_64",
    "NoiseOutX86_64Equal",
    "NoiseOutRISCV64Decode",
    "NoiseOutRISCV64Fetch",
    "NoiseOutRISCV64Boundary",
    "NoiseOutRISCV64Interleavings",
    "NoiseOutRISCV64Support",
    "NoiseOutRISCV64Scalar",
    "NoiseOutRISCV64",
    "NoiseOutRISCV64Equal",
)
EXPECTED_MODULES = (
    "Requirements/NoiseOut", "Reference/NoiseOut", "Models/NoiseOutImage",
    *(f"Models/NoiseOut{isa}" for isa in ARCHITECTURES),
    *(f"Requirements/NoiseOut{isa}" for isa in ARCHITECTURES),
    "Models/NoiseOutRISCV64Schedule",
    *(f"Requirements/NoiseOut{isa}Equal" for isa in ARCHITECTURES),
)
BASELINE = (
    "Proofs.Baseline", "Proofs.VarintLengthARM64Concurrency",
    "Proofs.VarintLengthX86_64Concurrency", "Proofs.VarintLengthRISCV64Concurrency",
    "Proofs.VarintLengthRISCV64Output", "Proofs.ShellSizeARM64Steps",
    "Proofs.ShellSizeX86_64Steps", "Proofs.ShellSizeRISCV64Steps",
    "Proofs.WakeAtRISCV64RAM", "Proofs.ShellPollSetRISCV64Boundary",
    "Proofs.RISCV64LinuxRAMData", "+Models.YamuxHeaderX86_64Trace", "+X86.Effects", "+X86.Theorems",
)
PRIOR_BASES = (
    ("64521fa93d7c3ca574b74c65f4d5f3b1fe810f66", "ccd6d95cdb4e9e0e7cd234582302072b40c91a7c", 703),
    ("06ce09408395357237795854d354a4c6ce6b7b46", "518c7dc50bbc712506884d9d3f04301bd35726e9", 659),
)
NOISE_PIN = "24f2ccdaeb9fb79a4af73c794f856c17c84a16db"
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := (args.takeWhile (· != "--forbidden")).toArray.map fun module => { module := module.toName }
  let additional := (args.dropWhile (· != "--forbidden")).drop 1
  let env ← importModules roots {} (loadExts := false)
  for module in env.header.moduleNames do
    if additional.contains module.toString || module.toString.startsWith "Proofs.NoiseOut" then
      throw (IO.userError s!"unexpected candidate provider in reviewed closure: {module}")
  IO.println s!"EXPECTED IMPORTS PASS {env.header.moduleNames.size} reviewed modules"
"""

def output(command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def run(command, **kwargs):
    subprocess.run(command, check=True, **kwargs)


def requirement_bytes(document):
    """Compare the entire document except the four CI-owned cells in each result row."""
    marker = b"\n## Results\n\n<!-- CI generates the tick table for each function here. -->\n"
    if document.count(marker) != 1:
        raise SystemExit("missing or ambiguous generated results boundary")
    requirements, results = document.split(marker)
    row = rb"^(\| (?:x86-64|ARM64|RISC-V) \|)(?: (?:\xe2\x9c\x85)? \|){4}$"
    return requirements, re.sub(row, rb"\1", results, flags=re.MULTILINE)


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
    for prior_candidate, prior_expected, provider_count in PRIOR_BASES:
        ancestry = subprocess.run(["git", "-C", str(args.candidate), "merge-base", "--is-ancestor",
                                   prior_candidate, args.commit], capture_output=True)
        if ancestry.returncode == 0:
            break
    else:
        raise SystemExit("candidate has no registered predecessor")
    prior = git(args.candidate, "diff", "--name-only", "--diff-filter=A",
                prior_expected, prior_candidate, "--", "lean/Proofs").splitlines()
    if len(prior) != provider_count:
        raise SystemExit("unexpected previously verified provider set")
    if git(args.trusted, "ls-tree", args.revision, *providers, *prior):
        raise SystemExit("candidate provider source exists in the reviewed checkout")
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", prior_candidate, args.commit, "--", *prior])
    source = ("docs/reference/noise.md", "docs/reference/connections.md", "include/state.inc")
    for path in source:
        if not git(args.trusted, "ls-tree", args.revision, path):
            raise SystemExit(f"missing internal requirement source: {path}")
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", prior_candidate,
         args.commit, "--", "include/state.inc", "verification/noise-nonce"])
    # The full files, including generated results, must still match the
    # independent expected revision in the tree comparison below.
    for path in source[:2]:
        def reviewed(revision):
            data = subprocess.check_output(["git", "-C", str(args.candidate), "show", f"{revision}:{path}"])
            return requirement_bytes(data)
        source_pin = "b45797d529660f10085667951b5c257ae5dff38d"
        if path == "docs/reference/connections.md":
            source_pin = "85063c1fd23836dfdb085d416d73ab091d1b6886"
        if reviewed(source_pin) != reviewed(args.commit):
            raise SystemExit(f"internal requirement changed: {path}")
    excluded = [f":(exclude){path}" for path in (*providers, *prior)]
    excluded.extend(SHARED["later_provider_exclusions"](args.candidate, args.revision, args.commit))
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
            shutil.copytree(source, modules / area)
        else:
            (modules / area).mkdir(parents=True, exist_ok=True)
    module_path = f"{modules}:{baseline_path}"
    compiler = sandbox(module_path, "rw") + [str(lean), "--tstack=400000", "-DwarningAsError=true"]

    source_root = args.trusted / "lean"

    def compile_reviewed(module):
        run(compiler + [f"--root={source_root}", "-o", str(modules / f"{module}.olean"),
                        str(source_root / f"{module}.lean")])

    nonce = args.trusted / "verification/noise-nonce"
    pinned = runpy.run_path(str(nonce / "check.py"))
    if NOISE_PIN not in (nonce / "lean/Imports/NOISE-PIN.md").read_text():
        raise SystemExit("unexpected Noise reference pin")
    pinned["check_vendor"](nonce)

    def compile_ref(module, sources):
        source = pinned["module_path"](sources, module)
        artifact = pinned["module_path"](modules, module, ".olean")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        for existing in artifact.parent.glob(artifact.stem + ".*"):
            existing.unlink()
        flags = []
        if setup := pinned["SETUPS"].get(module):
            header = root / "noise-imports.json"
            header.write_text(json.dumps({
                "name": module, "isModule": True, "importArts": {}, "dynlibs": [], "plugins": [],
                "options": {}, "imports": [
                    {"module": name, "importAll": False, "isExported": True, "isMeta": False}
                    for name in setup
                ],
            }))
            flags.append(f"--setup={header}")
        run(compiler + [f"--root={sources}", *flags, "-o", str(artifact), str(source)])

    for module in ("Compat.EthLibNoise", "Compat.EthLibPowMod"):
        compile_ref(module, nonce / "lean")
    for module in pinned["ETHLIB"]:
        compile_ref(module, nonce / "lean/Imports")
    print(f"ETHLIB PASS {NOISE_PIN}", flush=True)

    for module in EXPECTED_MODULES:
        compile_reviewed(module)
    expected_roots = [module.replace("/", ".") for module in EXPECTED_MODULES]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for path in [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]:
        for pattern in ["NoiseOut*.olean*", *(f"{name}.olean*" for name in prior)]:
            if list((path / "Proofs").glob(pattern)):
                raise SystemExit(f"unexpected provider artifact in expected closure: {pattern}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    run(reviewed + ["--run", str(import_audit), *expected_roots, "--forbidden",
                    *(f"Proofs.{name}" for name in prior)])
    exported = output(reviewed + ["--run", str(export_source)])
    args.export.write_text(json.dumps(json.loads(exported), sort_keys=True) + "\n")
    for filename in PROVIDERS:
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
    for isa in ARCHITECTURES:
        filename = f"NoiseOut{isa}Equal"
        prefix = f"Libp2p.NoiseOut.{isa}"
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
    with tempfile.TemporaryDirectory(prefix="noise-out-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
