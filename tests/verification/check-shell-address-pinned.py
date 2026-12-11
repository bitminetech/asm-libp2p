#!/usr/bin/env python3
"""Validate the shell-address baseline using the reviewed checkout."""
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

TARGETS = {"arm64": "ARM64", "x86_64": "X86_64", "riscv64": "RISCV64"}
FIXED = [
    "include/libp2p.inc", ".gitmodules", "lean/Imports", "lean/Models/SailPlatform", "lean-toolchain",
    "lakefile.toml", "lake-manifest.json", "platform/linux", "platform/build-all.sh",
    "docs/models/shell-address.md", "docs/models/shell-sockaddr.md",
    "platform/deps.sh", "platform/windows", "platform/macos", "tests/shell/loop.c",
    "tests/verification/check-shell-address-pinned.py", "tests/verification/check-yamux-pinned.py",
    "tests/verification/lean/CheckARM64Equal.lean", "tests/verification/lean/ReplayPreliminary.lean",
    "tests/verification/shell-address/ExportImage.lean", "tests/runner/check_shell_address_linked_images.py",
    "tests/runner/check_yamux_linked_images.py", ".github/workflows/shell-address-equal.yml",
]


def requirements_doc(repo: Path, revision: str) -> tuple[str, str]:
    sections = []
    for path, title in [
        ("docs/reference/shell.md", "Function `libp2p_shell_address`"),
        ("docs/reference/node.md", "Type `Address`"),
    ]:
        document = git(repo, "show", f"{revision}:{path}")
        section = re.search(rf"^## {re.escape(title)}\n.*?(?=^## |\Z)", document, re.M | re.S)
        if not section:
            raise SystemExit(f"missing reviewed {title}")
        sections.append(section[0])
    return sections[0], sections[1]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--architecture", choices=TARGETS, required=True)
    parser.add_argument("--layout", choices=("linux", "macos", "windows"), required=True)
    parser.add_argument("--candidate", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--trusted", type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--image", type=Path, required=True)
    args = parser.parse_args()
    architecture = TARGETS[args.architecture]
    expected = f"Requirements.ShellAddress{architecture}Equal"
    proof = f"Proofs.ShellAddress{architecture}Equal"
    prefix = f"Libp2p.ShellAddress.{architecture}"
    if args.architecture == "riscv64" and args.layout != "linux":
        raise SystemExit("RISC-V uses the Linux native address layout")
    variant = {"linux": ".Linux", "macos": ".MacOS", "windows": ".Windows"}[args.layout]
    pinned_claim = prefix + ("" if args.architecture == "riscv64" else variant) + ".requirements"
    if args.commit == args.revision:
        raise SystemExit("candidate and expected commits must differ")
    check_revision(args.candidate, args.commit)
    check_revision(args.trusted, args.revision)
    if args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
        raise SystemExit("expected checkout must be separate")
    if Path(__file__).resolve() != args.trusted / "tests/verification/check-shell-address-pinned.py":
        raise SystemExit("run the verifier from the pinned checkout")
    if git(args.trusted, "status", "--porcelain", "--untracked-files=all"):
        raise SystemExit("expected checkout must be clean")
    unchanged(args.candidate, args.revision, args.commit, FIXED)
    if requirements_doc(args.candidate, args.commit) != requirements_doc(args.trusted, args.revision):
        raise SystemExit("shell-address requirements differ from the reviewed checkpoint")
    lean = Path(shutil.which("lean")).resolve()
    if ((args.trusted / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.29.1" or
            not subprocess.check_output([str(lean), "--version"], text=True).startswith("Lean (version 4.29.1,")):
        raise SystemExit("unexpected Lean toolchain")
    prerequisites = ["+X86.Effects"] if args.architecture == "x86_64" else []
    supporting_proofs = (
        ["Execution"] if args.architecture == "riscv64" else ["Concurrency", "Execution"]
    )
    subprocess.run(["lake", "build", *prerequisites, *(f"Requirements.ShellAddress{isa}Equal" for isa in TARGETS.values()),
                    *(f"Proofs.ShellAddress{architecture}{suffix}" for suffix in supporting_proofs)], cwd=args.trusted, check=True)
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=args.trusted, text=True).strip()
    image = subprocess.check_output(["docker", "build", "--quiet", str(args.trusted / "platform/linux")],
                                    text=True).strip().splitlines()[-1]
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", image):
        raise SystemExit("unexpected artifact verifier image identity")
    with tempfile.TemporaryDirectory(prefix="shell-address-") as data:
        root = Path(data)
        proofs = root / "Proofs"
        proofs.mkdir()
        for artifact in (args.trusted / ".lake/build/lib/lean/Proofs").iterdir():
            if (artifact.is_file() and ".olean" in artifact.name and
                    artifact.name.split(".olean", 1)[0] != f"ShellAddress{architecture}Equal"):
                shutil.copyfile(artifact, proofs / artifact.name)
        source = proofs / f"ShellAddress{architecture}Equal.lean"
        source.write_text(git(args.candidate, "show", f"{args.commit}:lean/Proofs/ShellAddress{architecture}Equal.lean") + "\n")
        trusted_audit = sandbox(root, lean_path, args.trusted, lean, image) + [str(lean), "--tstack=400000"]
        audit = sandbox(root, f"{root}:{lean_path}", args.trusted, lean, image) + [str(lean), "--tstack=400000"]
        checks = args.trusted / "tests/verification/lean"
        subprocess.run(audit + ["-DwarningAsError=true", "-R", str(root),
                                "-o", str(source.with_suffix(".olean")), str(source)], check=True)
        theorem = prefix + variant + ".equal"
        checked = subprocess.check_output(audit + ["--run", str(checks / "CheckARM64Equal.lean"),
            proof, expected, theorem, pinned_claim, prefix + ".retires_schedule"], text=True)
        dependencies = []
        for module in re.findall(r"^DEPENDENCY ([A-Za-z0-9_.]+)$", checked, re.M):
            if module != proof and module.split(".")[0] in ("Proofs", "Requirements", "Models", "Reference"):
                dependency = Path("lean") / Path(*module.split(".")).with_suffix(".lean")
                if not (args.trusted / dependency).is_file():
                    raise SystemExit(f"missing reviewed source {dependency}")
                dependencies.append(str(dependency))
        if not dependencies:
            raise SystemExit("empty semantic dependency closure")
        unchanged(args.candidate, args.revision, args.commit, dependencies)
        print(next(line for line in checked.splitlines() if line.startswith("AXIOMS PASS ")), flush=True)
        subprocess.run(audit + ["--run", str(checks / "ReplayPreliminary.lean"), proof, theorem], check=True)
        exported = subprocess.check_output(trusted_audit + ["--run", str(checks.parent / "shell-address/ExportImage.lean"),
                                           args.architecture, args.layout],
                                           text=True)
        args.image.write_text(json.dumps(json.loads(exported)) + "\n")
        print(f"PINNED MODEL PASS {prefix}{variant}.requirements ({len(dependencies)} modules)", flush=True)
        print(f"candidate {args.commit}\nexpected {args.revision}", flush=True)


if __name__ == "__main__":
    main()
