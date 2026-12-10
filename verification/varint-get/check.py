#!/usr/bin/env python3
"""Check the varint reader equal theorems against an independently pinned closure."""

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

HERE = Path("verification/varint-get")
PB_VARINT = Path("verification/pb-varint")
MPLEX = Path("verification/mplex-header")
INTEGRATED_BASE = "7c85e8ee412286f73c191f817343cb4cdb05e3b4"
INTEGRATION_CHECKPOINT = "a94cf72389bf931a2706258a6961afa84d0c7612"
SHELL_ROOM_BASE = "be4f77d13fcbe4174ba6a550a56a0a18608174e9"
SHELL_ROOM_CHECKPOINT = "c910903dfd74547f8ca570fd9be29f61c77f655e"
PROTOBUF = PB_VARINT / "lean/Imports/EthLib/Networking/Encoding/Protobuf.lean"
PROTOBUF_SHA256 = "183bcdaec93c6d18760acf79d342cce2afbd7cb113f053ef130189d710b3a682"
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = tuple(f"VarintGet{isa}Equal" for isa in ARCHITECTURES)
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  let forbidden := ["Proofs.VarintGetARM64Equal", "Proofs.VarintGetX86_64Equal",
    "Proofs.VarintGetRISCV64Equal"].map String.toName
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  for provider in forbidden do
    if (env.getModuleIdx? provider).isSome then
      throw (IO.userError s!"unexpected candidate proof in reviewed closure: {provider}")
  for module in env.header.moduleNames do
    let leaf := (module.toString.splitOn ".").getD 1 ""
    if leaf.startsWith "ShellRoom" then
      throw (IO.userError s!"unexpected shell-room module in reviewed varint-get closure: {module}")
  IO.println s!"EXPECTED IMPORTS PASS {env.header.moduleNames.size} reviewed modules"
"""
REVIEWED_MODULES = (
    "Reference/VarintGet", "Models/VarintGet", "Proofs/VarintGetReference", "Proofs/VarintGetLoop",
    "Models/VarintGetARM64", "Proofs/VarintGetARM64", "Proofs/VarintGetARM64Concurrency",
    "Proofs/VarintGetARM64Replay", "Proofs/VarintGetARM64Terminal", "Proofs/VarintGetARM64Execution",
    "Models/VarintGetX86_64", "Proofs/VarintGetX86_64", "Proofs/VarintGetX86_64Replay",
    "Proofs/VarintGetX86_64Terminal", "Proofs/VarintGetX86_64Payload",
    "Proofs/VarintGetX86_64Tenth", "Proofs/VarintGetX86_64Execution",
    "Proofs/VarintGetX86_64Call", "Proofs/VarintGetX86_64Concurrency",
    "Models/VarintGetRISCV64", "Proofs/VarintGetRISCV64Fetch", "Proofs/VarintGetRISCV64Steps",
    "Proofs/VarintGetRISCV64Retirement", "Proofs/VarintGetRISCV64Boundary",
    "Proofs/VarintGetRISCV64Observed", "Proofs/VarintGetRISCV64Replay",
    "Proofs/VarintGetRISCV64Loop", "Proofs/VarintGetRISCV64Payload", "Proofs/VarintGetRISCV64Terminal",
    "Proofs/VarintGetRISCV64Execution", "Proofs/VarintGetRISCV64Call", "Proofs/VarintGetRISCV64Peers",
)
BASELINE = [
    *(f"Equal.VarintPut{isa}" for isa in ARCHITECTURES),
    "Proofs.VarintPutARM64Concurrency", "Proofs.VarintPutRISCV64Concurrency",
    "Proofs.VarintPutRISCV64RAM", "Proofs.VarintPutX86_64Concurrency",
    "Proofs.VarintLengthRISCV64Fetch", "Proofs.RISCV64LinuxRAMData",
    "Proofs.ShellSizeRISCV64Steps", "Proofs.ShellSizeX86_64Steps", "+X86.Effects",
]
VARINT = Path("lean/Imports/ethlib/EthLib/Networking/Encoding/Varint.lean")
VARINT_SHA256 = "24c8aeb8d3eb1606fef7c4e574c6ebe6010b7ab622d4a255130b7c2f4df7958f"


def output(command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def run(command, **kwargs):
    subprocess.run(command, check=True, **kwargs)


def integration_exclusions(repo, revision, fixed):
    if not (repo / "lean/Reference/ShellRoom.lean").is_file():
        return []
    git = SHARED["git"]
    immutable_extensions = git(repo, "diff", "--name-only", "--diff-filter=A", INTEGRATED_BASE,
                               INTEGRATION_CHECKPOINT, "--", *fixed,
                               ":(exclude)verification/varint-get", ":(exclude,glob)lean/*/VarintGet*.lean").splitlines()
    SHARED["unchanged"](repo, INTEGRATION_CHECKPOINT, revision, immutable_extensions)
    room_paths = git(repo, "diff", "--name-only", "--diff-filter=A", SHELL_ROOM_BASE,
                     SHELL_ROOM_CHECKPOINT, "--", *fixed).splitlines()
    if not room_paths or any(
        not re.fullmatch(r"lean/(?:Models|Proofs|Reference|Requirements)/ShellRoom[A-Za-z0-9_]*\.lean", path)
        and path not in (
            "tests/verification/check-shell-room-pinned.py",
            "tests/verification/shell-room/ExportImage.lean",
            "tests/runner/check_shell_room_linked_images.py",
        )
        for path in room_paths
    ):
        raise SystemExit("unexpected file in the reviewed shell-room registration")
    SHARED["unchanged"](repo, SHELL_ROOM_CHECKPOINT, revision, room_paths)

    # Replay-only additions have their own exact pinned checkouts and do not
    # provide Lean imports to the expected VarintGet environment.
    registered_checks = ["verification/pb-varint/check.py", "verification/pb-head/check.py"]
    room_builds = ["lakefile.toml", *(f"platform/{system}/build.sh" for system in ("linux", "macos", "windows"))]
    SHARED["unchanged"](repo, SHELL_ROOM_CHECKPOINT, revision, room_builds)
    return [f":(exclude){path}" for path in (*immutable_extensions, *room_paths, *registered_checks, *room_builds)]


def validate(args):
    for repo, revision in ((args.candidate, args.commit), (args.trusted, args.revision)):
        SHARED["check_revision"](repo, revision)
        if SHARED["git"](repo, "status", "--porcelain", "--untracked-files=all"):
            raise SystemExit(f"{repo}: expected clean checkout")
    if args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
        raise SystemExit("expected checkout must be separate")
    if Path(__file__).resolve() != args.trusted / HERE / "check.py":
        raise SystemExit("run this verifier from the pinned expected checkout")
    allowed = [f":(exclude)lean/Proofs/{name}.lean" for name in PROVIDERS]
    SHARED["unchanged"](args.candidate, args.revision, args.commit, [".", *allowed])
    fixed = ["lean", "verification", "tests/verification", "tests/runner", "tests/verify",
             ".gitmodules", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "platform"]
    reviewed_additions = [f":(exclude)lean/{module}.lean" for module in REVIEWED_MODULES]
    reviewed_additions += [f":(exclude)lean/Requirements/{name}.lean" for name in PROVIDERS]
    SHARED["unchanged"](args.trusted, INTEGRATED_BASE, args.revision,
                        fixed + reviewed_additions + allowed + [":(exclude)verification/varint-get"]
                        + integration_exclusions(args.trusted, args.revision, fixed))
    for name in PROVIDERS:
        path = f"lean/Proofs/{name}.lean"
        if (args.trusted / path).exists():
            pinned = SHARED["git"](args.trusted, "rev-parse", f"{args.revision}:{path}")
            submitted = SHARED["git"](args.candidate, "rev-parse", f"{args.commit}:{path}")
            if pinned != submitted:
                raise SystemExit(f"{path}: differing mirrored source")
            print(f"MIRROR {path} {pinned}", flush=True)
    for path, expected in ((PROTOBUF, PROTOBUF_SHA256), (VARINT, VARINT_SHA256)):
        if sha256((args.trusted / path).read_bytes()).hexdigest() != expected:
            raise SystemExit(f"{path}: differs from pinned EthLib source")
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
    run(compiler + [
        f"--root={args.trusted / PB_VARINT / 'lean/Imports'}", "-o",
        str(modules / "EthLib/Networking/Encoding/Protobuf.olean"), str(upstream),
    ])
    print(f"PROTOBUF SOURCE PASS {PROTOBUF_SHA256}", flush=True)
    expected_modules = [f"Requirements/{name}" for name in PROVIDERS]
    for module in (*REVIEWED_MODULES, *expected_modules):
        compile_reviewed(module)
    expected_roots = [module.replace("/", ".") for module in (*REVIEWED_MODULES, *expected_modules)]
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
    run(reviewed + ["--run", str(import_audit), *expected_roots])
    exported = output(reviewed + ["--run", str(export_source)])
    args.export.write_text(json.dumps(json.loads(exported), sort_keys=True) + "\n")
    for isa in ARCHITECTURES:
        filename = f"VarintGet{isa}Equal"
        candidate = staged_source / "Proofs" / f"{filename}.lean"
        candidate.parent.mkdir(parents=True, exist_ok=True)
        path = f"lean/Proofs/{filename}.lean"
        candidate.write_bytes(subprocess.check_output(["git", "-C", str(args.candidate), "show",
                                                      f"{args.commit}:{path}"]))
        # Keep reviewed imports read-only. Admit only the one resulting module
        # into the audit overlay and reject indirect output paths.
        emitted = root / f"emitted-{isa}"
        emitted.mkdir()
        artifact = emitted / f"{filename}.olean"
        run(sandbox(module_path, writable=emitted) + audit + [
            "-DwarningAsError=true", f"--root={staged_source}", "-o", str(artifact), str(candidate),
        ])
        if set(emitted.iterdir()) != {artifact} or not stat.S_ISREG(artifact.lstat().st_mode):
            raise SystemExit(f"unexpected candidate artifact from {isa}")
        shutil.copyfile(artifact, modules / "Proofs" / artifact.name)
        prefix = f"Libp2p.VarintGet.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        check = output(reviewed + [
            "--run", str(args.trusted / HERE / "CheckEqual.lean"),
            proof_module, expected_module, theorem, f"{prefix}.requirements",
            "Libp2p.VarintGet.scan_eq_reference", "Libp2p.VarintGet.readVarint_lex",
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
    with tempfile.TemporaryDirectory(prefix="varint-get-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
