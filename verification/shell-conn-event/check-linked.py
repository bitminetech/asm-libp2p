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
# Drop now checks space inline before closing. All six internal call sites encode the same private, three-word request.
SETUP = {
    "arm64": "a9060be1 f9003be3 910183e1",
    "riscv64": "f8ae fcb2 e136 188c",
    "x86_64": "4889742430 4889542438 48894c2440 488d742430",
}


def callers(runner, listing, isa, start, relocations, flush):
    normal = [shared["instruction_bytes"](isa, ins) for ins in SETUP[isa].split()]
    # The RISC-V flush loop uses fixed-width instructions throughout.
    fixed = [shared["instruction_bytes"](isa, ins) for ins in "06b13823 06c13c23 08d13023 07010593".split()] if isa == "riscv64" else normal
    found = set()
    for i, (pc, raw, op, _) in enumerate(listing):
        sequence = fixed if pc == flush else normal
        if op not in {"callq", "call", "bl", "jal"} or i < len(sequence):
            continue
        rows = listing[i - len(sequence):i]
        if [r[1] for r in rows] != sequence:
            continue
        if call_target(isa, pc, raw) != start:
            raise ValueError(f"{runner}: wrong connection event target at {pc:#x}")
        position = rows[0][0]
        for address, data, _, _ in listing[i - len(sequence):i + 1]:
            if address != position or any(address < r + 8 and r < address + len(data) for r in relocations):
                raise ValueError(f"{runner}: discontinuous or relocated event call at {address:#x}")
            position += len(data)
        found.add(pc)
    if flush not in found:
        raise ValueError(f"{runner}: missing flush caller")
    if len(found) != 6:
        raise ValueError(f"{runner}: expected six connection event calls, found {len(found)}")


run = shared["run"]
instructions = shared["instructions"]
relocation_addresses = shared["relocation_addresses"]

SYMBOL = "libp2p_shell_conn_event"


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
    listing = list(instructions(run(objdump, "-d", str(runner)), isa))
    relocations = relocation_addresses(system, runner, objdump, readobj)
    flush_offset = {
        "linux-arm64": 212,
        "linux-x86_64": 222,
        "linux-riscv64": 236,
        "macos-arm64": 220,
        "macos-x86_64": 229,
        "windows-arm64": 228,
        "windows-x86_64": 232,
    }[target]
    key = ("_" if system == "macos" else "") + "libp2p_shell_flush_probe"
    matches = re.findall(rf"^([0-9a-fA-F]+) [Tt] {key}$", names, re.M)
    if len(matches) != 1:
        raise ValueError(f"{runner}: missing or ambiguous flush entry")
    callers(runner, listing, isa, start, relocations, int(matches[0], 16) + flush_offset)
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
