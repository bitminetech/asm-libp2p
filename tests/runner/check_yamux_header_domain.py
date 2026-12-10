#!/usr/bin/env python3
"""Exercise each ISA's helper in isolation under the pinned build image.

The tested body is extracted from source. The companion image check compares
the corresponding assembled library object; neither check is a Lean proof.
"""
from pathlib import Path
import subprocess

for isa, target, emulator in (
    ("x86_64", "x86_64-linux-gnu", "qemu-x86_64"),
    ("arm64", "aarch64-linux-gnu", "qemu-aarch64"),
    ("riscv64", "riscv64-linux-gnu", "qemu-riscv64"),
):
    source = Path(f"asm/core/{isa}/mux.s").read_text()
    body = source.split("LOCAL_FUNCTION libp2p_yamux_header\n", 1)[1].split(
        "END_FUNCTION libp2p_yamux_header", 1)[0]
    body = body.replace("    UNWIND_END_PROLOGUE\n", "")
    asm = Path(f"build/yamux-header-domain-{isa}.s")
    exe = Path(f"build/yamux-header-domain-{isa}")
    asm.write_text(".text\n.globl libp2p_yamux_header\nlibp2p_yamux_header:\n" + body)
    subprocess.run(["clang", f"--target={target}", "-O2", "-Wall", "-Wextra",
                    "-Werror", "-static", "-fuse-ld=lld",
                    "tests/runner/yamux_header_domain.c", str(asm), "-o", str(exe)],
                   check=True)
    print(isa, flush=True)
    subprocess.run([emulator, str(exe)], check=True)
