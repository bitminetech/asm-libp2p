#!/usr/bin/env python3
"""Check the GossipSub seen-cache metadata equal theorems against an independently pinned closure."""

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

HERE = Path("verification/seen-args")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = (
    "SeenArgsARM64", "SeenArgsARM64Concurrency", "SeenArgsARM64Equal",
    "SeenArgsX86_64Steps", "SeenArgsX86_64", "SeenArgsX86_64Concurrency", "SeenArgsX86_64Equal",
    *(f"SeenArgsRISCV64{suffix}" for suffix in (
        "Decode", "Fetch", "Boundary", "Steps", "Interleavings", "", "Equal"
    )),
)
EXPECTED_MODULES = (
    "Reference/SeenArgs",
    *(f"Models/SeenArgs{isa}" for isa in ARCHITECTURES),
    *(f"Requirements/SeenArgs{isa}" for isa in ARCHITECTURES),
    "Models/SeenArgsRISCV64Schedule",
    *(f"Requirements/SeenArgs{isa}Equal" for isa in ARCHITECTURES),
)
BASELINE = (
    "Reference.PeerAt", "Models.RISCV64Placement", "Models.VarintLengthARM64",
    "Models.VarintLengthX86_64Trace", "Models.YamuxHeaderX86_64Trace", "Models.WakeAtRISCV64",
    "Proofs.Baseline", "Proofs.RISCV64LinuxRAM",
    "Proofs.ShellSizeARM64Steps", "Proofs.ShellSizeX86_64Steps",
    "Proofs.ShellSizeRISCV64Steps", "Proofs.ShellRoomRISCV64Steps",
    "Proofs.ShellPollSetRISCV64Boundary", "Proofs.ShellPollSetRISCV64RAM",
    "Proofs.WakeAtRISCV64RAM", "Proofs.VarintLengthRISCV64Output",
    *(f"Proofs.VarintLength{isa}Concurrency" for isa in ARCHITECTURES),
    "Proofs.VarintLengthRISCV64Fetch", "+X86.Effects",
)
PRIOR = (
    ("29a0a8436bb6aff8ead1a75a1deab82289668084", "e8f7c9d4e8f257b7967ed0b34cf3f848180bf584", None, 77),
    ("78489722653b02877421106ab74ab05f747528e2", "979292e521277b9a67961a2081fd2f0e26e3c904", "SeenArgsKeep", 15),
)
FORBIDDEN = ("McArgs", "SeenArgs", "BackoffSecs", "QRoom", "ListScore", "ListOutbound", "PeerOther")
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  let forbidden := ["Proofs.McArgs", "Proofs.SeenArgs", "Proofs.BackoffSecs", "Proofs.QRoom",
    "Proofs.ListScore", "Proofs.ListOutbound", "Proofs.PeerOther"]
  for module in env.header.moduleNames do
    if forbidden.any (fun provider => module.toString.startsWith provider) then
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
    if git(args.trusted, "ls-tree", args.revision, *providers):
        raise SystemExit("candidate provider source exists in the reviewed checkout")
    earlier = set()
    for reviewed, verified, leaf, count in PRIOR:
        if leaf is not None and not (args.trusted / f"lean/Reference/{leaf}.lean").is_file():
            continue
        paths = git(args.candidate, "diff", "--name-only", "--diff-filter=A",
                    reviewed, verified, "--",
                    "lean/Proofs" if leaf is None else f":(glob)lean/Proofs/{leaf}*.lean").splitlines()
        if len(paths) != count:
            raise SystemExit("unexpected prior verified provider set")
        run(["git", "-C", str(args.candidate), "diff", "--exit-code", verified,
             args.commit, "--", *paths])
        earlier.update(paths)
    excluded = [f":(exclude){path}" for path in (*providers, *sorted(earlier))]
    excluded.extend(SHARED["later_provider_exclusions"](args.candidate, args.revision, args.commit))
    run(["git", "-C", str(args.candidate), "diff", "--exit-code", args.revision,
         args.commit, "--", ".", *excluded])
    if (args.trusted / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.29.1":
        raise SystemExit("unexpected toolchain registration")


def check(args, root):
    validate(args)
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
    for area in ("Reference", "Models", "Requirements", "Proofs"):
        source = project_artifacts / area
        if source.is_dir():
            shutil.copytree(source, modules / area, ignore=shutil.ignore_patterns(*(f"{name}*" for name in FORBIDDEN)))
        else:
            (modules / area).mkdir(parents=True, exist_ok=True)
    module_path = f"{modules}:{baseline_path}"
    compiler = sandbox(module_path, "rw") + [str(lean), "--tstack=400000", "-DwarningAsError=true"]

    source_root = args.trusted / "lean"

    def compile_reviewed(module):
        run(compiler + [f"--root={source_root}", "-o", str(modules / f"{module}.olean"),
                        str(source_root / f"{module}.lean")])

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
        for name in FORBIDDEN:
            if list((path / "Proofs").glob(f"{name}*.olean*")):
                raise SystemExit(f"unexpected provider artifact in expected closure: {name}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    run(reviewed + ["--run", str(import_audit), *expected_roots])
    run(reviewed + ["--run", str(args.trusted / HERE / "CheckVectors.lean")])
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
        filename = f"SeenArgs{isa}Equal"
        prefix = f"Libp2p.SeenArgs.{isa}"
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
    for lemma in ("fieldsFit", "tablesFit", "shift_slots"):
        run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                        "Reference.SeenArgs", f"Libp2p.SeenArgs.{lemma}"])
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
    with tempfile.TemporaryDirectory(prefix="seen-args-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
