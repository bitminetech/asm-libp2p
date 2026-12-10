#!/usr/bin/env python3
"""Check the complete leaf in each linked shell-loop binary."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import runpy
from pathlib import Path

shared = runpy.run_path(str(Path(__file__).with_name("check_yamux_linked_images.py")))
run = shared["run"]
instructions = shared["instructions"]
relocation_addresses = shared["relocation_addresses"]

SYMBOL = "libp2p_shell_size"
# RISC-V includes the four branch immediates after static relocation.
ENCODINGS = {
    "x86_64": (
        "488b0f 4c8b4708 4885c9 7449 4881f900000100 7740 4981f800100000 7237 "
        "4981f800000040 772e 4983c007 4983e0f8 4d8d4820 49c7c208010000 "
        "4c8d5918 4d6bdb10 4d01d3 4889c8 490fafc1 4c01d8 488906 31c0 c3 b802000000 c3"
    ),
    "arm64": (
        "f9400002 f9400403 b40002a2 d2a00029 eb09005f 54000248 d2820009 eb09007f 540001e3 "
        "d2a80009 eb09007f 54000188 91001c63 927df063 91008064 d2802105 91006046 "
        "d2800209 9b0914c6 9b041847 f9000027 d2800000 d65f03c0 d2800040 d65f03c0"
    ),
    "riscv64": (
        "6110 6514 ce15 62c1 02c2ec63 6285 0256e963 400002b7 02d2e563 069d 9ae1 "
        "02068713 10800793 01860813 42c1 02580833 983e 02e608b3 98c2 0115b023 4501 8082 4509 8082"
    ),
}


def check(target: str, runner: Path, objdump: str, nm: str, readobj: str,
          model: Path | None) -> None:
    system, isa = target.split("-", 1)
    symbol = "_" + SYMBOL if system == "macos" else SYMBOL
    entries = re.findall(rf"^([0-9a-fA-F]+) [Tt] {symbol}$",
                         run(nm, "--defined-only", str(runner)), re.M)
    if len(entries) != 1:
        raise ValueError(f"{runner}: expected one defined {symbol}, found {entries}")
    start = int(entries[0], 16)
    encodings = [shared["instruction_bytes"](isa, token) for token in ENCODINGS[isa].split()]
    if model is not None:
        data = json.loads(model.read_text())
        if data["target"] != isa:
            raise ValueError(f"{model}: architecture differs from the candidate")
        raw = bytes(data["bytes"])
        widths = data["widths"]
        if not raw or sum(widths) != len(raw) or not all(1 <= width <= 15 for width in widths):
            raise ValueError(f"{model}: invalid linked instruction extents")
        encodings = []
        offset = 0
        for width in widths:
            encodings.append(raw[offset:offset + width])
            offset += width
    end = start + sum(map(len, encodings))
    listing = run(objdump, "-dr", f"--start-address={start:#x}", f"--stop-address={end:#x}", str(runner))
    if re.search(r"\b(?:R_[A-Z0-9_]+|IMAGE_REL_[A-Z0-9_]+)\b", listing):
        raise ValueError(f"{runner}: unresolved text relocation")
    cursor = start
    expected = []
    for encoding in encodings:
        expected.append((cursor, encoding))
        cursor += len(encoding)
    actual = list(instructions(listing, isa))
    if [(pc, raw) for pc, raw, _, _ in actual] != expected:
        raise ValueError(f"{runner}: linked bytes or instruction boundaries differ")
    if any(start < pc + 8 and pc < end
           for pc in relocation_addresses(system, runner, objdump, readobj)):
        raise ValueError(f"{runner}: runtime relocation overlaps the leaf")
    digest = hashlib.sha256(runner.read_bytes()).hexdigest()
    print(f"{target} {symbol} {start:#x}..{end:#x} sha256 {digest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=shared["TARGETS"])
    parser.add_argument("runner", type=Path)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--readobj", default="llvm-readobj")
    parser.add_argument("--model", type=Path)
    args = parser.parse_args()
    check(args.target, args.runner, args.objdump, args.nm, args.readobj, args.model)
