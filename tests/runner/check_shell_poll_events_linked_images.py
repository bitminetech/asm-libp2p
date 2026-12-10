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

SYMBOL = "libp2p_shell_poll_events"
ENCODINGS = {
    ("x86_64", "posix"): "488b3f 0fb744fe06 488902 31c0 c3",
    ("x86_64", "windows"): "488b3f 48c1e704 0fb7443e0a 488902 31c0 c3",
    ("arm64", "posix"): "f9400000 8b000c21 79400c20 f9000040 d2800000 d65f03c0",
    ("arm64", "windows"): "f9400000 8b001021 79401420 f9000040 d2800000 d65f03c0",
    ("riscv64", "posix"): "6108 050e 95aa 0065d503 e208 4501 8082",
}


def check(target: str, runner: Path, objdump: str, nm: str, readobj: str,
          model: Path | None, shell_object: Path | None) -> None:
    system, isa = target.split("-", 1)
    layout = "windows" if system == "windows" else "posix"
    symbol = SYMBOL
    probe = ("_" if system == "macos" else "") + SYMBOL + "_probe"
    names = run(nm, "--defined-only", str(runner))
    entries = re.findall(rf"^([0-9a-fA-F]+) [Tt] {symbol}$", names, re.M)
    aliases = re.findall(rf"^([0-9a-fA-F]+) [Tt] {probe}$", names, re.M)
    if len(aliases) != 1:
        raise ValueError(f"{runner}: expected one defined runner probe")
    if system == "macos":
        if shell_object is None:
            raise ValueError("Mach-O verification requires the linked shell test object")
        # ld64 can omit a coincident local symbol from the final symbol table.
        object_names = run(nm, "--defined-only", str(shell_object))
        locals_ = re.findall(rf"^([0-9a-fA-F]+) t {symbol}$", object_names, re.M)
        object_aliases = re.findall(rf"^([0-9a-fA-F]+) [Tt] {probe}$", object_names, re.M)
        if len(locals_) != 1 or object_aliases != locals_ or (entries and entries != aliases):
            raise ValueError(f"{runner}: local leaf and runner probe must share an address")
    elif entries != aliases:
        raise ValueError(f"{runner}: local leaf and runner probe must share an address")
    start = int(aliases[0], 16)
    encodings = [shared["instruction_bytes"](isa, token) for token in ENCODINGS[isa, layout].split()]
    if model is not None:
        data = json.loads(model.read_text())
        if (data["target"], data["layout"]) != (isa, layout):
            raise ValueError(f"{model}: architecture or layout differs from the candidate")
        raw = bytes(data["bytes"])
        widths = data["widths"]
        if not raw or sum(widths) != len(raw) or not all(1 <= width <= 15 for width in widths):
            raise ValueError(f"{model}: invalid linked instruction extents")
        if widths != list(map(len, encodings)) or raw != b"".join(encodings):
            raise ValueError(f"{model}: artifact catalog and reviewed proof image differ")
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
    parser.add_argument("--shell-object", type=Path)
    args = parser.parse_args()
    check(args.target, args.runner, args.objdump, args.nm, args.readobj, args.model, args.shell_object)
