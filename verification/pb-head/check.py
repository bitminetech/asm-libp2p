#!/usr/bin/env python3
"""Check the protobuf header equal theorems against an independently pinned closure."""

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

HERE = Path("verification/pb-head")
PB_VARINT = Path("verification/pb-varint")
MPLEX = Path("verification/mplex-header")
CHECKED_MPLEX = "3bcea042b5190e74d13bbb551053438ac692067f"
CUMULATIVE_CANDIDATE = "0c1b52d9cd068f3238f0283ff9ab75a8b8a0caa6"
CUMULATIVE_EXPECTED = "4ab5bd279b1f1ab28273581ec68618d5c57aa1a8"
INTEGRATED_BASE = "7d82aa64afe4096edd095327e30b57a0fec2cd22"
PB_VARINT_RELOCATIONS_SHA256 = "9b77940910293261d524a90e2b2bbf4a48defd329415d6ba5b51870e3321c623"
PB_VARINT_PLACEMENT_SHA256 = "290efeaa69fad8031e2166431b86601cc7789fe93a4035bc881f136e03b46a7c"
PB_VARINT_COMPAT_SHA256 = "733bd7af70b69471fa2083074c97b18e5eae2098857ceb113bf9efe76340f9a7"
PB_VARINT_POLL_EVENTS_SHA256 = "a05462679093a31dd3b2668f4092878a3aeb1bd88a4f8751858319f6aa3261f0"
PB_VARINT_PB_SIZE_SHA256 = "a5ad183e4503a1ccea8a3d7a21eb4ecba1918db52014c85b6334bc1009052fac"
PB_VARINT_SHELL_ROOM_SHA256 = "455a3d5d9c32584c52007e8105db7ece62ab9ad4a77f979c0f19657427822250"
PB_VARINT_EXTENSIONS_SHA256 = "c79daf45e9fd6730b79c6bd369ef6cdf343564be8a97384753eb13b673df7954"
POLL_EVENTS_BASE = "65e73f6f91affeba0806f97b7d31243254b2ceca"
POLL_EVENTS_CHECKPOINT = "e910f5c9474763418bc6933088e1e57d7370b22d"
PB_VARINT_POLL_SET_SHA256 = "3c77fb1cd42f799cc96b35cf7d1bb128d80bef04644a9c5ab27ef50eb8603ec5"
POLL_SET_BASE = "cf641c5474a5a743ec2598ea9e9227985241fe96"
POLL_SET_CHECKPOINT = "7a3934f40bc5dd87438bfa9463cf6134168fd41c"
PB_SIZE_BASE = "be4f77d13fcbe4174ba6a550a56a0a18608174e9"
PB_SIZE_CHECKPOINT = "c3808103d056cef0f0f36a6e758f420f431c9d2c"
VARINT_GET_BASE = "7c85e8ee412286f73c191f817343cb4cdb05e3b4"
VARINT_GET_CHECKPOINT = "040a829fb9b958432f1b29245da64e381c3d85f6"
SHELL_ROOM_BASE = "be4f77d13fcbe4174ba6a550a56a0a18608174e9"
SHELL_ROOM_CHECKPOINT = "c910903dfd74547f8ca570fd9be29f61c77f655e"
PROTOBUF = PB_VARINT / "lean/Imports/EthLib/Networking/Encoding/Protobuf.lean"
PROTOBUF_SHA256 = "183bcdaec93c6d18760acf79d342cce2afbd7cb113f053ef130189d710b3a682"
CHECKS = Path("tests/verification")
SHARED = runpy.run_path(str(Path(__file__).resolve().parents[2] / CHECKS / "check-yamux-pinned.py"))
EXTENSIONS = runpy.run_path(str(Path(__file__).resolve().parents[2] / "verification/reviewed-extensions.py"))
PLACEMENT = runpy.run_path(str(Path(__file__).resolve().parents[2] / MPLEX / "reviewed-placement.py"))
PB_PLACEMENT = runpy.run_path(str(Path(__file__).resolve().parents[2] / PB_VARINT / "reviewed-placement.py"))
ARCHITECTURES = ("ARM64", "X86_64", "RISCV64")
PROVIDERS = tuple(f"PBHead{isa}Equal" for isa in ARCHITECTURES)
EXPECTED_IMPORT_AUDIT = r"""
import Lean

open Lean

def main (args : List String) : IO Unit := do
  let (expected, tail) := args.span (· != "--forbidden")
  let forbidden := (["Proofs.PBHeadARM64Equal", "Proofs.PBHeadX86_64Equal",
    "Proofs.PBHeadRISCV64Equal"] ++ tail.drop 1).map String.toName
  initSearchPath (← findSysroot)
  let roots := expected.toArray.map fun module => { module := module.toName }
  let env ← importModules roots {} (loadExts := false)
  for provider in forbidden do
    if (env.getModuleIdx? provider).isSome then
      throw (IO.userError s!"unexpected candidate proof in reviewed closure: {provider}")
  for module in env.header.moduleNames do
    let leaf := (module.toString.splitOn ".").getD 1 ""
    if leaf.startsWith "ShellPollEvents" || leaf.startsWith "ShellPollSet" || leaf.startsWith "PBSize" ||
        leaf.startsWith "VarintGet" || leaf.startsWith "ShellRoom" ||
        leaf.startsWith "WakeAt" || leaf.startsWith "ShellSockaddr" then
      throw (IO.userError s!"unexpected extension in reviewed protobuf closure: {module}")
  IO.println s!"EXPECTED IMPORTS PASS {env.header.moduleNames.size} reviewed modules"
"""
MODULES = {
    "ARM64": ("ARM64", "ARM64Concurrency"),
    "X86_64": ("X86_64", "X86_64Concurrency"),
    "RISCV64": ("RISCV64", "RISCV64Fetch", "RISCV64Boundary", "RISCV64Frame",
                "RISCV64Concurrency", "RISCV64Execution"),
}
CALLEES = {
    "ARM64": ("Libp2p.VarintPut.ARM64.equal",),
    "X86_64": ("Libp2p.VarintPut.X86_64.equal",),
    "RISCV64": ("Libp2p.VarintPut.RISCV64.equal", "Libp2p.VarintPut.RISCV64.actual_execution_reference_closed"),
}
BASELINE = [
    *(f"Equal.VarintPut{isa}" for isa in ARCHITECTURES),
    "Proofs.VarintLengthARM64Concurrency", "Proofs.VarintLengthRISCV64RAM",
    "Proofs.VarintLengthRISCV64Fetch", "Proofs.VarintPutRISCV64Output",
    "Proofs.VarintPutRISCV64Concurrency", "Proofs.VarintPutRISCV64Schedule",
    "+X86.Effects",
]


def output(command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def run(command, **kwargs):
    subprocess.run(command, check=True, **kwargs)


def poll_events_exclusions(repo, revision):
    if not (repo / "lean/Reference/ShellPollEvents.lean").is_file():
        return []
    files = SHARED["git"](repo, "diff", "--name-only", "--diff-filter=A",
                          POLL_EVENTS_BASE, POLL_EVENTS_CHECKPOINT,
                          "--", "lean", "tests/verification").splitlines()
    SHARED["unchanged"](repo, POLL_EVENTS_CHECKPOINT, revision, files)
    original = SHARED["git"](repo, "show", f"{INTEGRATED_BASE}:lakefile.toml")
    registered = original.replace('"Reference.ShellEntry",',
                                  '"Reference.ShellEntry", "Reference.ShellPollEvents",', 1)
    if (repo / "lean/Reference/ShellPollSet.lean").is_file():
        poll_set_files = SHARED["git"](repo, "diff", "--name-only", "--diff-filter=A",
                                        POLL_SET_BASE, POLL_SET_CHECKPOINT,
                                        "--", "lean", "tests/verification").splitlines()
        if not poll_set_files or any(
            not re.fullmatch(r"lean/(?:Models|Proofs|Reference|Requirements)/ShellPollSet[A-Za-z0-9_]*\.lean", path)
            and path not in ("tests/verification/check-shell-poll-set-pinned.py",
                             "tests/verification/shell-poll-set/ExportImage.lean")
            for path in poll_set_files
        ):
            raise SystemExit("unexpected module in the reviewed poll-set registration")
        SHARED["unchanged"](repo, POLL_SET_CHECKPOINT, revision, poll_set_files)
        files.extend(poll_set_files)
        registered = registered.replace('"Reference.ShellPollEvents",',
                                        '"Reference.ShellPollEvents", "Reference.ShellPollSet",', 1)
    if (repo / "lean/Reference/PBSize.lean").is_file():
        size_files = SHARED["git"](repo, "diff", "--name-only", "--diff-filter=A",
                                   PB_SIZE_BASE, PB_SIZE_CHECKPOINT, "--", "lean").splitlines()
        if not size_files or any(not re.fullmatch(
                r"lean/(?:Models|Proofs|Reference|Requirements)/PBSize[A-Za-z0-9_]*\.lean", path)
                for path in size_files):
            raise SystemExit("unexpected module in the reviewed protobuf-size registration")
        provider_paths = [path for path in size_files if path.startswith("lean/Proofs/")]
        providers_present = SHARED["git"](repo, "ls-tree", revision, *provider_paths).splitlines()
        if providers_present and len(providers_present) != len(provider_paths):
            raise SystemExit("partial PBSize provider set in expected tree")
        if not providers_present:
            size_files = [path for path in size_files if not path.startswith("lean/Proofs/")]
        SHARED["unchanged"](repo, PB_SIZE_CHECKPOINT, revision, size_files)
        files.extend(size_files)
    if (repo / "lean/Reference/VarintGet.lean").is_file():
        getter_files = SHARED["git"](repo, "diff", "--name-only", "--diff-filter=A",
                                     VARINT_GET_BASE, VARINT_GET_CHECKPOINT, "--", "lean").splitlines()
        if not getter_files or any(not re.fullmatch(
                r"lean/(?:Models|Proofs|Reference|Requirements)/VarintGet[A-Za-z0-9_]*\.lean", path)
                for path in getter_files):
            raise SystemExit("unexpected module in the reviewed varint-get registration")
        SHARED["unchanged"](repo, VARINT_GET_CHECKPOINT, revision, getter_files)
        files.extend(getter_files)
    if (repo / "lean/Reference/ShellRoom.lean").is_file():
        room_files = SHARED["git"](repo, "diff", "--name-only", "--diff-filter=A",
                                   SHELL_ROOM_BASE, SHELL_ROOM_CHECKPOINT,
                                   "--", "lean", "tests/verification").splitlines()
        if not room_files or any(
            not re.fullmatch(r"lean/(?:Models|Proofs|Reference|Requirements)/ShellRoom[A-Za-z0-9_]*\.lean", path)
            and path not in ("tests/verification/check-shell-room-pinned.py",
                             "tests/verification/shell-room/ExportImage.lean")
            for path in room_files
        ):
            raise SystemExit("unexpected module in the reviewed shell-room registration")
        SHARED["unchanged"](repo, SHELL_ROOM_CHECKPOINT, revision, room_files)
        files.extend(room_files)
        registered = registered.replace('"Reference.ShellPollSet",',
                                        '"Reference.ShellPollSet", "Reference.ShellRoom",', 1)
    return [*(f":(exclude){path}" for path in files), *EXTENSIONS["exclusions"](repo, revision, registered)]



def validate(args):
    for repo, revision in ((args.candidate, args.commit), (args.trusted, args.revision)):
        SHARED["check_revision"](repo, revision)
        if SHARED["git"](repo, "status", "--porcelain", "--untracked-files=all"):
            raise SystemExit(f"{repo}: expected clean checkout")
    if args.commit == args.revision or args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
        raise SystemExit("expected checkout must be separate")
    if Path(__file__).resolve() != args.trusted / HERE / "check.py":
        raise SystemExit("run this verifier from the pinned expected checkout")
    fixed = [".gitmodules", "lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
             "platform", "tests/runner", "tests/verification", "tests/verify",
             "verification", "docs/models/pb-head.md", "docs/reference/gossipsub.md",
             ".github/workflows"]
    allowed = [f":(exclude)lean/Proofs/{name}.lean" for name in PROVIDERS]
    prior = []
    historical = subprocess.run(
        ["git", "-C", str(args.candidate), "merge-base", "--is-ancestor", CUMULATIVE_CANDIDATE, args.commit],
        capture_output=True,
    )
    if historical.returncode == 0:
        git = SHARED["git"]
        prior = git(args.candidate, "diff", "--name-only", "--diff-filter=A",
                    CUMULATIVE_EXPECTED, CUMULATIVE_CANDIDATE, "--", "lean/Proofs").splitlines()
        if len(prior) != 721 or git(args.trusted, "ls-tree", args.revision, *prior):
            raise SystemExit("unexpected cumulative provider set in the reviewed checkout")
        SHARED["unchanged"](args.candidate, CUMULATIVE_CANDIDATE, args.commit, prior)
    SHARED["unchanged"](args.candidate, args.revision, args.commit,
                        fixed + allowed + [f":(exclude){path}" for path in prior]
                        + [f":(exclude){HERE / 'check.py'}"])
    placement_files = PLACEMENT["exclusions"](args.trusted, args.revision, SHARED["git"])
    SHARED["unchanged"](args.trusted, CHECKED_MPLEX, args.revision, [
        ":(glob)lean/*/MplexHeader*.lean", str(MPLEX), *placement_files,
    ])
    pb_placement = PB_PLACEMENT["exclusions"](args.trusted, args.revision, SHARED["git"])
    SHARED["unchanged"](args.trusted, INTEGRATED_BASE, args.revision, [
        "lean", str(MPLEX), str(PB_VARINT), "tests/verification",
        ".gitmodules", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        f":(exclude){PB_VARINT / 'check.py'}",
        ":(exclude)lean/Models/PBHead.lean", ":(exclude)lean/Reference/PBHead.lean",
        *(f":(exclude)lean/Requirements/{name}.lean" for name in PROVIDERS), *allowed,
        *poll_events_exclusions(args.trusted, args.revision), *placement_files, *pb_placement,
    ])
    prior_checker = args.trusted / PB_VARINT / "check.py"
    approved_checker = PB_VARINT_COMPAT_SHA256
    if pb_placement and (args.trusted / "lean/Reference/PBSize.lean").is_file() and not (
            args.trusted / "lean/Proofs/PBSize.lean").is_file():
        approved_checker = "f6f4308387d00ad3a51762db8243711eac6103c4e8e0c2c4b3292e19d5eb43b3"
    elif pb_placement:
        approved_checker = PB_VARINT_RELOCATIONS_SHA256
    elif placement_files:
        approved_checker = PB_VARINT_PLACEMENT_SHA256
    elif any((args.trusted / f"lean/Reference/{leaf}.lean").is_file() for leaf, *_ in EXTENSIONS["REGISTRATIONS"]):
        approved_checker = PB_VARINT_EXTENSIONS_SHA256
    elif (args.trusted / "lean/Reference/ShellRoom.lean").is_file():
        approved_checker = PB_VARINT_SHELL_ROOM_SHA256
    elif (args.trusted / "lean/Reference/PBSize.lean").is_file():
        approved_checker = PB_VARINT_PB_SIZE_SHA256
    elif (args.trusted / "lean/Reference/ShellPollSet.lean").is_file():
        approved_checker = PB_VARINT_POLL_SET_SHA256
    elif (args.trusted / "lean/Reference/ShellPollEvents.lean").is_file():
        approved_checker = PB_VARINT_POLL_EVENTS_SHA256
    if sha256(prior_checker.read_bytes()).hexdigest() != approved_checker:
        raise SystemExit("protobuf varint checker differs from the reviewed integration variant")
    for name in PROVIDERS:
        source = f"lean/Proofs/{name}.lean"
        if (args.trusted / source).exists():
            pinned = SHARED["git"](args.trusted, "rev-parse", f"{args.revision}:{source}")
            submitted = SHARED["git"](args.candidate, "rev-parse", f"{args.commit}:{source}")
            if pinned != submitted:
                raise SystemExit(f"{source}: differing candidate provider in reviewed tree")
            print(f"MIRROR {source} {pinned}", flush=True)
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

    compile_reviewed("Proofs/MplexHeader")
    for isa in ARCHITECTURES:
        trusted_modules = [f"Proofs/MplexHeader{module}" for module in MODULES[isa]]
        trusted_modules += [f"Requirements/MplexHeader{isa}Equal", f"Proofs/MplexHeader{isa}Equal"]
        for module in (f"Models/MplexHeader{isa}", *trusted_modules):
            compile_reviewed(module)
    upstream = args.trusted / PROTOBUF
    if sha256(upstream.read_bytes()).hexdigest() != PROTOBUF_SHA256:
        raise SystemExit("protobuf reference differs from pinned EthLib source")
    run(compiler + [
        f"--root={args.trusted / PB_VARINT / 'lean/Imports'}", "-o",
        str(modules / "EthLib/Networking/Encoding/Protobuf.olean"), str(upstream),
    ])
    print(f"PROTOBUF SOURCE PASS {PROTOBUF_SHA256}", flush=True)
    upstream_modules = ["Models/PBVarint", "Reference/PBVarint"]
    for isa in ARCHITECTURES:
        upstream_modules += [f"Requirements/PBVarint{isa}Equal"]
    expected_modules = ["Models/PBHead", "Reference/PBHead"]
    expected_modules += [f"Requirements/{name}" for name in PROVIDERS]
    for module in upstream_modules + expected_modules:
        compile_reviewed(module)
    expected_roots = [module.replace("/", ".") for module in expected_modules]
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
    for isa in ARCHITECTURES:
        filename = f"PBHead{isa}Equal"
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
        prefix = f"Libp2p.PBHead.{isa}"
        theorem = f"{prefix}.equal"
        proof_module = f"Proofs.{filename}"
        expected_module = f"Requirements.{filename}"
        prerequisites = [
            *CALLEES[isa], f"Libp2p.MplexHeader.{isa}.placement_equal",
            "Libp2p.PBHead.key_matches_caller", "Libp2p.PBHead.caller_wire",
            "Libp2p.PBHead.wire_eq_varints", "Libp2p.PBHead.wire_matches_record",
        ]
        checks = [
            (theorem, f"{prefix}.requirements", CHECKS / "lean/CheckARM64Equal.lean"),
            (f"{prefix}.placement_equal", f"{prefix}.PlacementClaim", MPLEX / "CheckPlacement.lean"),
        ]
        for name, requirement, checker in checks:
            check = output(reviewed + [
                "--run", str(args.trusted / checker),
                proof_module, expected_module, name, requirement, *prerequisites,
            ])
            print(next(line for line in check.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
            run(reviewed + ["--run", str(args.trusted / CHECKS / "lean/ReplayPreliminary.lean"),
                            proof_module, name])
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
    with tempfile.TemporaryDirectory(prefix="pb-head-") as tmp:
        check(args, Path(tmp))


if __name__ == "__main__":
    main()
