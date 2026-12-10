#!/usr/bin/env python3
"""Check libp2p_observed against a separately reviewed immutable checkout."""
import argparse
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

shared = runpy.run_path(str(Path(__file__).with_name("check-yamux-pinned.py")))
git = shared["git"]
check_revision = shared["check_revision"]
unchanged = shared["unchanged"]
sandbox = shared["sandbox"]

PROFILES = {
    "arm64": ("ARM64", ["Proofs.VarintPutARM64Concurrency"], [
        "Models.ObservedARM64", "Proofs.ObservedARM64", "Proofs.ObservedARM64Locality"]),
    "x86_64": ("X86_64", ["Proofs.VarintLengthX86_64Concurrency", "Proofs.VarintPutX86_64"], [
        "Models.ObservedX86_64", "Proofs.ObservedX86_64", "Proofs.ObservedX86_64Locality"]),
    "riscv64": ("RISCV64", ["Proofs.VarintPutRISCV64Concurrency", "Proofs.VarintPutRISCV64Fetch"], [
        "Models.ObservedRISCV64", "Proofs.ObservedRISCV64", "Proofs.ObservedRISCV64Boundary",
        "Proofs.ObservedRISCV64Copy", "Proofs.ObservedRISCV64Linear",
        "Proofs.ObservedRISCV64Program", "Proofs.ObservedRISCV64Output"]),
}
FIXED = [
    ".gitmodules", "lean/Imports", "lean/Models/SailPlatform", "lean-toolchain",
    "lakefile.toml", "lake-manifest.json", "platform/linux", "platform/build-all.sh",
    "platform/deps.sh", "platform/macos/link-runner.sh", "docs/models/observed.md",
    "verification/observed", "tests/runner/observed.c", "tests/runner/observed-linux.sh",
    "tests/verification/check-observed-pinned.py", "tests/verification/check-yamux-pinned.py",
    "tests/verification/lean/CheckARM64Equal.lean", "tests/verification/lean/ReplayPreliminary.lean",
    "tests/verification/observed", "tests/verify/observed_linked_image.py",
    "tests/verify/varint_put_linked_image.py", ".github/workflows/observed-equal.yml",
]


def requirements_doc(repo, revision):
    section = re.search(r"^## Function `libp2p_observed`\n.*?(?=^## Function `|\Z)",
                        git(repo, "show", f"{revision}:docs/reference/identify.md"), re.M | re.S)
    if not section:
        raise SystemExit("missing libp2p_observed requirements")
    return section[0]


def module_source(module):
    return Path(*module.split(".")).with_suffix(".lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", choices=PROFILES, required=True)
    parser.add_argument("--candidate", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--trusted", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--image", type=Path, required=True)
    args = parser.parse_args()
    isa, prerequisites, modules = PROFILES[args.architecture]
    expected = f"Requirements.Observed{isa}Equal"
    proof = f"Proofs.Observed{isa}Equal"
    prefix = f"Libp2p.Observed.{isa}"
    check_revision(args.candidate, args.commit)
    check_revision(args.trusted, args.revision)
    if args.revision == args.commit:
        raise SystemExit("candidate and reviewed expectation must be distinct revisions")
    if (args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate) or
            args.candidate.is_relative_to(args.trusted)):
        raise SystemExit("expected checkout must be separate")
    if Path(__file__).resolve() != args.trusted / "tests/verification/check-observed-pinned.py":
        raise SystemExit("run the verifier from the pinned checkout")
    if git(args.trusted, "status", "--porcelain", "--untracked-files=all"):
        raise SystemExit("expected checkout must be clean")
    unchanged(args.candidate, args.revision, args.commit, FIXED)
    if requirements_doc(args.candidate, args.commit) != requirements_doc(args.trusted, args.revision):
        raise SystemExit("libp2p_observed requirements differ from the reviewed revision")
    lean = Path(shutil.which("lean")).resolve()
    if ((args.trusted / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.29.1" or
            not subprocess.check_output([str(lean), "--version"], text=True).startswith("Lean (version 4.29.1,")):
        raise SystemExit("unexpected Lean toolchain")
    subprocess.run(["lake", "build", "Proofs.Baseline", *prerequisites], cwd=args.trusted, check=True)
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=args.trusted, text=True).strip()
    image = subprocess.check_output(["docker", "build", "--quiet", str(args.trusted / "platform/linux")],
                                    text=True).strip().splitlines()[-1]
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", image):
        raise SystemExit("unexpected verifier image identity")
    with tempfile.TemporaryDirectory(prefix="observed-equal-") as temporary:
        work = Path(temporary)
        objects = work / "objects"
        built = args.trusted / ".lake/build/lib/lean"
        # Copy only the Lean build products of the independently checked prerequisites.
        shutil.copytree(built, objects, ignore=shutil.ignore_patterns("*.lean", "*.ilean", "*.hash", "*.trace"))
        (objects / module_source(proof).with_suffix(".olean")).unlink(missing_ok=True)
        env = sandbox(work, f"{objects}:{lean_path}", args.trusted, lean, image)
        reference = args.trusted / "verification/observed/compile_reference.py"
        subprocess.run(env + ["python3", "-I", str(reference), str(objects), "--lean", str(lean)], check=True)
        run_lean = env + [str(lean), "--tstack=400000", "-DwarningAsError=true"]

        def compile_module(module, root):
            relative = module_source(module)
            object_file = objects / relative.with_suffix(".olean")
            object_file.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(run_lean + ["--root", str(root), "-o", str(object_file),
                                      str(root / relative)], check=True)

        for module in [*modules, "Requirements.Observed", expected]:
            compile_module(module, args.trusted / "lean")
        subprocess.run(run_lean + ["--run",
            str(args.trusted / "tests/verification/observed/CheckExpected.lean"), expected], check=True)
        candidate_root = work / "candidate"
        candidate_source = candidate_root / module_source(proof)
        candidate_source.parent.mkdir(parents=True)
        candidate_source.write_text(git(args.candidate, "show", f"{args.commit}:lean/{module_source(proof)}") + "\n")
        compile_module(proof, candidate_root)
        theorem = prefix + ".equal"
        checks = args.trusted / "tests/verification/lean"
        dependencies = subprocess.check_output(run_lean + [
            "--run", str(checks / "CheckARM64Equal.lean"), proof, expected, theorem,
            prefix + ".requirements", prefix + ".scheduled_baseline",
            "Libp2p.Observed.wire_eq_toBytes",
        ], text=True)
        closure = []
        for module in re.findall(r"^DEPENDENCY ([A-Za-z0-9_.]+)$", dependencies, re.M):
            if module != proof and module.split(".")[0] in ("Proofs", "Requirements", "Models", "Reference"):
                path = Path("lean") / module_source(module)
                if not (args.trusted / path).is_file():
                    raise SystemExit(f"missing reviewed source {path}")
                closure.append(str(path))
        if not closure:
            raise SystemExit("empty semantic dependency closure")
        unchanged(args.candidate, args.revision, args.commit, closure)
        print(next(line for line in dependencies.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
        subprocess.run(run_lean + ["--run", str(checks / "ReplayPreliminary.lean"), proof, theorem], check=True)
        exported = subprocess.check_output(run_lean + ["--run",
            str(args.trusted / f"tests/verification/observed/Export{isa}.lean")], text=True)
        args.image.write_text(json.dumps(json.loads(exported)) + "\n")
        print(f"PINNED MODEL PASS {prefix}.requirements ({len(closure)} modules)", flush=True)
        print(f"candidate {args.commit}\nexpected {args.revision}", flush=True)


if __name__ == "__main__":
    main()
