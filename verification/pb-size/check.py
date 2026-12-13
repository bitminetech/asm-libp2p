#!/usr/bin/env python3
"""Check the protobuf record-size equal theorems against an independently pinned closure."""

import argparse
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

HERE = Path("verification/pb-size")
PB_VARINT = Path("verification/pb-varint")
MPLEX = Path("verification/mplex-header")
PROTOBUF = PB_VARINT / "lean/Imports/EthLib/Networking/Encoding/Protobuf.lean"
PROTOBUF_SHA256 = "183bcdaec93c6d18760acf79d342cce2afbd7cb113f053ef130189d710b3a682"
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = (
    "PBSize",
    "PBSizeARM64", "PBSizeARM64Locality", "PBSizeARM64Equal",
    "PBSizeX86_64", "PBSizeX86_64Locality", "PBSizeX86_64Equal",
    *(f"PBSizeRISCV64{scope}" for scope in (
        "Decode", "Fetch", "RAM", "Steps", "Boundary", "Closed", "Loop", "Invocation", "Equal"
    )),
)
EXPECTED_MODULES = (
    "Reference/PBSize",
    *(f"Models/PBSize{scope}" for scope in (
        "ARM64", "ARM64Execution", "X86_64", "RISCV64", "RISCV64Call"
    )),
    *(f"Requirements/PBSize{isa}Equal" for isa in ARCHITECTURES),
)
BASELINE = (
    "Equal.VarintPutARM64", "Proofs.VarintLength",
    *(f"Proofs.VarintLength{isa}Concurrency" for isa in ARCHITECTURES),
    "Proofs.ShellPollEventsRISCV64Boundary", "Proofs.ShellEntryRISCV64RAM",
    "Proofs.ShellEntryRISCV64Steps", "Proofs.ShellSizeRISCV64Steps",
    "+X86.Effects",
)
CUMULATIVE_CANDIDATE = "b87402288ebcf808e6df3568079d453a60935f40"
CUMULATIVE_EXPECTED = "b6931ef463aa5de68fd62517cd8d357e95434e1e"
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := (args.takeWhile (· != "--forbidden")).toArray.map fun module => { module := module.toName }
  let additional := (args.dropWhile (· != "--forbidden")).drop 1
  let env ← importModules roots {} (loadExts := false)
  for module in env.header.moduleNames do
    if additional.contains module.toString || module.toString.startsWith "Proofs.PBSize" then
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
    fixed = [".gitmodules", "lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
             "platform", "tests/runner", "tests/verification", "tests/verify",
             "verification", "docs/models/pb-size.md", "docs/reference/peer-ids.md",
             ".github/workflows"]
    providers = [f":(exclude)lean/Proofs/{name}.lean" for name in PROVIDERS]
    prior = []
    historical = subprocess.run(
        ["git", "-C", str(args.candidate), "merge-base", "--is-ancestor", CUMULATIVE_CANDIDATE, args.commit],
        capture_output=True,
    )
    if historical.returncode == 0:
        git = SHARED["git"]
        prior = git(args.candidate, "diff", "--name-only", "--diff-filter=A",
                    CUMULATIVE_EXPECTED, CUMULATIVE_CANDIDATE, "--", "lean/Proofs").splitlines()
        if len(prior) != 643:
            raise SystemExit("unexpected cumulative provider set")
        if git(args.trusted, "ls-tree", args.revision, *prior,
               *(f"lean/Proofs/{name}.lean" for name in PROVIDERS)):
            raise SystemExit("candidate provider source exists in the reviewed checkout")
        SHARED["unchanged"](args.candidate, CUMULATIVE_CANDIDATE, args.commit, prior)
    SHARED["unchanged"](args.candidate, args.revision, args.commit,
                        fixed + providers + [f":(exclude){path}" for path in prior])
    for name in PROVIDERS:
        source = f"lean/Proofs/{name}.lean"
        if (args.trusted / source).exists():
            pinned = SHARED["git"](args.trusted, "rev-parse", f"{args.revision}:{source}")
            submitted = SHARED["git"](args.candidate, "rev-parse", f"{args.commit}:{source}")
            if pinned != submitted:
                raise SystemExit(f"{source}: differing inert source in reviewed tree")
    if (args.trusted / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.29.1":
        raise SystemExit("unexpected toolchain registration")
    return tuple(f"Proofs.{Path(path).stem}" for path in prior)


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

    run(sandbox(baseline_path, "rw") + [
        "python3", "-I", str(args.trusted / MPLEX / "build-reference.py"),
        "--lean", str(lean), "--output", str(modules), "--baseline", str(project_artifacts),
    ])
    print("ETHLIB PASS 1db5572e8a2fe0b0404741f619511cb9f2a496ef", flush=True)
    module_path = f"{modules}:{baseline_path}"
    compiler = sandbox(module_path, "rw") + [str(lean), "--tstack=400000", "-DwarningAsError=true"]

    source_root = args.trusted / "lean"

    def compile_reviewed(module):
        run(compiler + [f"--root={source_root}", "-o", str(modules / f"{module}.olean"),
                        str(source_root / f"{module}.lean")])

    upstream = args.trusted / PROTOBUF
    if sha256(upstream.read_bytes()).hexdigest() != PROTOBUF_SHA256:
        raise SystemExit("protobuf reference differs from pinned EthLib source")
    run(compiler + [
        f"--root={args.trusted / PB_VARINT / 'lean/Imports'}", "-o",
        str(modules / "EthLib/Networking/Encoding/Protobuf.olean"), str(upstream),
    ])
    print(f"PROTOBUF SOURCE PASS {PROTOBUF_SHA256}", flush=True)
    for module in EXPECTED_MODULES:
        compile_reviewed(module)
    expected_roots = [module.replace("/", ".") for module in EXPECTED_MODULES]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    for name in PROVIDERS:
        if any((modules / "Proofs").glob(f"{name}.olean*")):
            raise SystemExit(f"unexpected candidate provider artifact in expected overlay: {name}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    run(reviewed + ["--run", str(import_audit), *expected_roots, "--forbidden", *prior])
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
        filename = f"PBSize{isa}Equal"
        prefix = f"Libp2p.PBSize.{isa}"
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
    for lemma, module in (
        ("size_matches_record", "Reference.PBSize"),
        ("legacy_key_length", "Proofs.PBSize"),
        ("adapter_small", "Proofs.PBSize"),
        ("adapter_large", "Proofs.PBSize"),
    ):
        run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                        module, f"Libp2p.PBSize.{lemma}"])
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
    with tempfile.TemporaryDirectory(prefix="pb-size-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
