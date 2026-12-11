#!/usr/bin/env python3
"""Check the byte comparison theorems against an independently pinned closure."""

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

HERE = Path("verification/byte-comparison")
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
LEAF = runpy.run_path(str(Path(__file__).resolve().parent.parent / "byte-equality/check.py"))
PROVIDERS = tuple(f"ByteComparison{isa}Equal" for isa in ARCHITECTURES)
EXPECTED_MODULES = (
    "Models/ByteComparisonImages",
    "Models/ByteComparisonARM64",
    "Models/ByteComparisonRISCV64",
    "Models/ByteComparisonX86_64",
    "Reference/ByteComparison",
    "Proofs/ByteComparison",
    "Proofs/ByteComparisonARM64Run",
    "Proofs/ByteComparisonARM64Steps",
    "Proofs/ByteComparisonARM64Prefix",
    "Proofs/ByteComparisonARM64Frame",
    "Proofs/ByteComparisonARM64Guards",
    "Proofs/ByteComparisonARM64Finish",
    "Proofs/ByteComparisonARM64Mismatch",
    "Proofs/ByteComparisonARM64Memory",
    "Proofs/ByteComparisonARM64Compose",
    "Proofs/ByteComparisonARM64Result",
    "Proofs/ByteComparisonARM64Call",
    "Proofs/ByteComparisonARM64Unequal",
    "Proofs/ByteComparisonARM64Invocation",
    "Proofs/ByteComparisonARM64Locality",
    "Proofs/ByteComparisonARM64Schedule",
    "Proofs/ByteComparisonARM64Bounds",
    "Proofs/ByteComparisonARM64ABI",
    "Proofs/ByteComparisonARM64Effects",
    "Proofs/ByteComparisonARM64Public",
    "Proofs/ByteComparisonRISCV64Decode",
    "Proofs/ByteComparisonRISCV64Fetch",
    "Proofs/ByteComparisonRISCV64Branches",
    "Proofs/ByteComparisonRISCV64Memory",
    "Proofs/ByteComparisonRISCV64Retire",
    "Proofs/ByteComparisonRISCV64Scalar",
    "Proofs/ByteComparisonRISCV64Edges",
    "Proofs/ByteComparisonRISCV64Linked",
    "Proofs/ByteComparisonRISCV64Frame",
    "Proofs/ByteComparisonRISCV64Boundary",
    "Proofs/ByteComparisonRISCV64Reference",
    "Proofs/ByteComparisonRISCV64Locality",
    "Proofs/ByteComparisonRISCV64Registers",
    "Proofs/ByteComparisonRISCV64LocalRegisters",
    "Proofs/ByteComparisonRISCV64LocalMemory",
    "Proofs/ByteComparisonRISCV64Descriptor",
    "Proofs/ByteComparisonRISCV64Dispatch",
    "Proofs/ByteComparisonRISCV64Prefix",
    "Proofs/ByteComparisonRISCV64Suffix",
    "Proofs/ByteComparisonRISCV64Saved",
    "Proofs/ByteComparisonRISCV64Matched",
    "Proofs/ByteComparisonRISCV64LocalPath",
    "Proofs/ByteComparisonRISCV64Events",
    "Proofs/ByteComparisonRISCV64Guard",
    "Proofs/ByteComparisonRISCV64Mismatch",
    "Proofs/ByteComparisonRISCV64Unequal",
    "Proofs/ByteComparisonRISCV64MemoryResult",
    "Proofs/ByteComparisonRISCV64Entry",
    "Proofs/ByteComparisonRISCV64Certified",
    "Proofs/ByteComparisonRISCV64Invocation",
    "Proofs/ByteComparisonRISCV64Schedule",
    "Proofs/ByteComparisonRISCV64Trace",
    "Proofs/ByteComparisonX86_64Steps",
    "Proofs/ByteComparisonX86_64Dispatch",
    "Proofs/ByteComparisonX86_64Exit",
    "Proofs/ByteComparisonX86_64Link",
    "Proofs/ByteComparisonX86_64Matched",
    "Proofs/ByteComparisonX86_64Unequal",
    "Proofs/ByteComparisonX86_64ABI",
    "Proofs/ByteComparisonX86_64Invocation",
    "Proofs/ByteComparisonX86_64Locality",
    "Proofs/ByteComparisonX86_64Schedule",
    "Proofs/ByteComparisonX86_64Trace",
    "Proofs/ByteComparisonX86_64Public",
    "Proofs/ByteComparisonX86_64Bounds",
    "Proofs/ByteComparisonX86_64Effects",
    "Requirements/ByteComparisonARM64Equal",
    "Requirements/ByteComparisonRISCV64Equal",
    "Requirements/ByteComparisonX86_64Equal",
)
BASELINE = LEAF["BASELINE"] + (
    "Proofs.MplexHeaderARM64",
    "Proofs.MplexHeaderX86_64",
    "Proofs.VarintPutRISCV64Output",
)
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for root in args.take 5 do
    let env ← importModules #[{module := root.toName}] {} (loadExts := false)
    for module in env.header.moduleNames do
      if (args.drop 5).contains module.toString then
        throw (IO.userError s!"unexpected candidate provider in reviewed closure: {module}")
    for isa in ["ARM64", "X86_64", "RISCV64"] do
      if env.contains ("Libp2p.ByteComparison." ++ isa ++ ".equal").toName then
        throw (IO.userError s!"unexpected candidate theorem in reviewed closure: {isa}")
    IO.println s!"EXPECTED IMPORTS PASS {root}: {env.header.moduleNames.size} reviewed modules"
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
             "verification", "docs/models/byte-comparison.md", "docs/reference", "asm",
             ".github/workflows"]
    providers = [f":(exclude)lean/Proofs/{name}.lean" for name in PROVIDERS]
    SHARED["unchanged"](args.candidate, args.revision, args.commit, fixed + providers)
    for name in PROVIDERS:
        source = f"lean/Proofs/{name}.lean"
        if (args.trusted / source).is_file():
            # Cumulative tree guards require inert mirrors. No mirrored source
            # is compiled before the independent expected audit has passed.
            SHARED["unchanged"](args.candidate, args.revision, args.commit, [source])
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
    for area in ("Reference", "Models", "Requirements", "Proofs", "EthLib"):
        source = project_artifacts / area
        if source.is_dir():
            shutil.copytree(source, modules / area, ignore=shutil.ignore_patterns("ByteEquality*", "ByteComparison*"))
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

    for module in LEAF["EXPECTED_MODULES"]:
        compile_reviewed(module)
    for name in LEAF["PROVIDERS"]:
        compile_reviewed(f"Proofs/{name}")
    for module in EXPECTED_MODULES:
        compile_reviewed(module)
    expected_roots = [f"Requirements.{name}" for name in PROVIDERS]
    audit = [str(lean), "--tstack=400000"]
    reviewed = sandbox(module_path) + audit
    export_source = args.trusted / HERE / "ExportImage.lean"
    run(compiler + [f"--root={args.trusted / HERE}", "-o", str(modules / "ExportImage.olean"),
                    str(export_source)])
    expected_roots.append("ExportImage")
    callee_source = root / "CalleeExport.lean"
    shutil.copyfile(args.trusted / "verification/byte-equality/ExportImage.lean", callee_source)
    run(compiler + [f"--root={root}", "-o", str(modules / "CalleeExport.olean"), str(callee_source)])
    expected_roots.append("CalleeExport")
    for name in PROVIDERS:
        paths = [modules, *(Path(path) for path in baseline_path.split(os.pathsep))]
        if any(list((path / "Proofs").glob(f"{name}.olean*")) for path in paths):
            raise SystemExit(f"unexpected candidate provider artifact in expected overlay: {name}")
    import_audit = root / "CheckExpectedImports.lean"
    import_audit.write_text(EXPECTED_IMPORT_AUDIT)
    run(reviewed + ["--run", str(import_audit), *expected_roots, *(f"Proofs.{name}" for name in PROVIDERS)])
    exported = output(reviewed + ["--run", str(export_source)])
    args.export.write_text(json.dumps(json.loads(exported), sort_keys=True) + "\n")
    callee = output(reviewed + ["--run", str(callee_source)])
    args.callee_export.write_text(json.dumps(json.loads(callee), sort_keys=True) + "\n")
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
        filename = f"ByteComparison{isa}Equal"
        prefix = f"Libp2p.ByteComparison.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        check = output(reviewed + [
            "--run", str(args.trusted / CHECKS / "lean/CheckARM64Equal.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements", f"Libp2p.ByteEquality.{isa}.equal",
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
    parser.add_argument("--callee-export", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--docker", nargs="+", default=["docker"])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="byte-comparison-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
