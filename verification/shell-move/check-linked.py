#!/usr/bin/env python3
"""Check the complete leaf in each linked shell-loop binary."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import runpy
from pathlib import Path

root = Path(__file__).resolve().parents[2]
shared = runpy.run_path(str(root / "tests/runner/check_yamux_linked_images.py"))
call_target = runpy.run_path(str(root / "verification/mplex-header/check-linked.py"))["call_target"]
# Exact descriptor stores, argument setup and first use after the local call.
SETUP = {
    "arm64": ("910183e0 d2800029 a9007c09 a9015416 cb1502d6 a902581f aa0003e1 91008262", "f9000e76"),
    "riscv64": ("07010513 00100293 00553023 00053423 01453823 01353c23 02053023 413a0a33 03453423 00050593 02048613", "0144bc23"),
    "x86_64": ("488d7c2430 48c70701000000 48c7470800000000 4c896f10 4c896718 48c7472000000000 "
               "4d29e5 4c896f28 4889fe 488d5320", "4c896b18"),
}


def caller(runner, objdump, isa, start, relocations):
    before, after = SETUP[isa]
    sequence = [shared["instruction_bytes"](isa, ins) for ins in before.split()]
    continuation = shared["instruction_bytes"](isa, after)
    listing = list(shared["instructions"](run(objdump, "-d", str(runner)), isa))
    found = []
    for i, (pc, raw, op, operands) in enumerate(listing):
        if op not in {"callq", "call", "bl", "jal"} or i < len(sequence) or i + 1 >= len(listing):
            continue
        rows = listing[i - len(sequence):i]
        if [r[1] for r in rows] != sequence:
            continue
        if call_target(isa, pc, raw) != start or listing[i + 1][1] != continuation:
            raise ValueError(f"{runner}: changed shell call or result handling at {pc:#x}")
        position = rows[0][0]
        for address, data, _, _ in listing[i - len(sequence):i + 2]:
            if address != position or any(address < r + 8 and r < address + len(data) for r in relocations):
                raise ValueError(f"{runner}: discontinuous or relocated shell call at {address:#x}")
            position += len(data)
        found.append(pc)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected exactly one reviewed shell call, found {len(found)}")

run = shared["run"]
instructions = shared["instructions"]
relocation_addresses = shared["relocation_addresses"]

SYMBOL = "libp2p_shell_move"


def check(target: str, runner: Path, objdump: str, nm: str, readobj: str,
          model: Path, shell_object: Path | None) -> None:
    system, isa = target.split("-", 1)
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
    data = json.loads(model.read_text())[isa]
    raw = bytes(data["bytes"])
    offsets = data["offsets"]
    widths = [b - a for a, b in zip(offsets, offsets[1:] + [len(raw)])]
    if not raw or not offsets or offsets[0] != 0 or not all(1 <= width <= 15 for width in widths):
        raise ValueError(f"{model}: invalid instruction extents")
    caller(runner, objdump, isa, start, relocation_addresses(system, runner, objdump, readobj))
    end = start + len(raw)
    listing = run(objdump, "-dr", f"--start-address={start:#x}", f"--stop-address={end:#x}", str(runner))
    if re.search(r"\b(?:R_[A-Z0-9_]+|IMAGE_REL_[A-Z0-9_]+)\b", listing):
        raise ValueError(f"{runner}: unresolved text relocation")
    cursor = start
    expected = []
    for width in widths:
        offset = cursor - start
        expected.append((cursor, raw[offset:offset + width]))
        cursor += width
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
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--shell-object", type=Path)
    args = parser.parse_args()
    check(args.target, args.runner, args.objdump, args.nm, args.readobj, args.model, args.shell_object)
