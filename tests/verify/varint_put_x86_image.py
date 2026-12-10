#!/usr/bin/env python3
"""Compare all x86-64 archive members with the instruction image proved in Lean.

This is an artifact check, not an equality verification. It requires the pinned
build container's llvm tools and rejects relocations inside the proved image.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MODEL = ROOT / "lean/Models/VarintPutX86_64.lean"
TARGETS = ("linux-x86_64", "macos-x86_64", "windows-x86_64")


def run(*args):
    return subprocess.check_output(args, cwd=ROOT)


def main():
    source = MODEL.read_text()
    match = re.search(r"def image : List UInt8 :=\s*\[([^]]+)\]", source)
    if not match:
        raise ValueError("x86-64 proof image missing or ambiguous")
    words = re.findall(r"0x[0-9a-fA-F]+", match.group(1))
    if len(words) != 68:
        raise ValueError("unexpected x86-64 proof image length")
    expected = [int(word, 16) for word in words]
    for target in TARGETS:
        obj = Path("build") / target / "libp2p.o"
        archive = Path("build") / target / "libasm-libp2p.a"
        members = run("llvm-ar", "t", str(archive)).decode().splitlines()
        if members.count("libp2p.o") != 1:
            raise ValueError(f"{target}: archive member missing or duplicated")
        if run("llvm-ar", "p", str(archive), "libp2p.o") != (ROOT / obj).read_bytes():
            raise ValueError(f"{target}: object differs from archive member")
        text = run("llvm-objdump", "-dr", "--disassemble-symbols=libp2p_varint_put", str(obj)).decode()
        labels = list(re.finditer(r"^([0-9a-fA-F]+) <libp2p_varint_put>:$", text, re.M))
        if len(labels) != 1:
            raise ValueError(f"{target}: missing or duplicate function symbol")
        base = int(labels[0].group(1), 16)
        instructions = {}
        for line in text[labels[0].end():].splitlines():
            inst = re.match(r"^\s*([0-9a-fA-F]+):\s+((?:[0-9a-fA-F]{2}\s+)+)", line)
            if inst:
                addr, data = int(inst.group(1), 16), bytes.fromhex(inst.group(2))
                for offset, byte in enumerate(data):
                    if addr + offset in instructions:
                        raise ValueError(f"{target}: duplicate instruction address")
                    instructions[addr + offset] = byte
        relocs = run("llvm-objdump", "-r", str(obj)).decode()
        text_section = False
        for line in relocs.splitlines():
            section = re.match(r"^RELOCATION RECORDS FOR \[([^]]+)\]:$", line)
            if section:
                text_section = section.group(1) in (".text", "__text")
                continue
            reloc = re.match(r"^([0-9a-fA-F]+)\s+\S+\s+\S+", line)
            if text_section and reloc and base <= int(reloc.group(1), 16) < base + len(expected):
                raise ValueError(f"{target}: relocation within function image")
        actual = [instructions.get(base + i) for i in range(len(expected))]
        if actual != expected:
            raise ValueError(f"{target}: instruction image differs from Lean model")
        print(f"PASS {target}: archive member matches x86-64 proof image ({len(expected)} bytes)")


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        sys.exit(1)
