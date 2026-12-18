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
# The generic writer remains independently callable through its test alias.
# Acceptance now publishes a fixed-size record immediately after conversion.
ADDRESS_CALL = {
    "linux-arm64": 196, "linux-x86_64": 227, "linux-riscv64": 216,
    "macos-arm64": 212, "macos-x86_64": 286,
    "windows-arm64": 188, "windows-x86_64": 242,
}
PUBLICATION = {
    "arm64": "f90002d8 d2800709 d280002a a9002ae9 f9000af8 f9400a8b 8b09016b f9000a8b d2800000",
    "riscv64": "016a3023 03800313 006ab023 00100393 007ab423 016ab823 01093383 006383b3 00793823 00000513",
    "x86_64": "4d897d00 49c70638000000 49c7460801000000 4d897e10 4883451038 31c0",
}


def publication(target, names, listing, relocations):
    system, isa = target.split("-", 1)
    prefix = "_" if system == "macos" else ""

    def entry(helper):
        name = prefix + "libp2p_shell_" + helper + "_probe"
        matches = re.findall(rf"^([0-9a-fA-F]+) [Tt] {name}$", names, re.M)
        if len(matches) != 1:
            raise ValueError(f"expected one {name}")
        return int(matches[0], 16)

    pc = entry("accept") + ADDRESS_CALL[target]
    code = {address: raw for address, raw, _, _ in listing}
    call = code.get(pc)
    if not call or call_target(isa, pc, call) != entry("address"):
        raise ValueError("missing address conversion before pending event")
    cursor = pc + len(call)
    for token in PUBLICATION[isa].split():
        expected = shared["instruction_bytes"](isa, token)
        if code.get(cursor) != expected:
            raise ValueError(f"changed pending event publication at {cursor:#x}")
        cursor += len(expected)
    if any(pc < r + 8 and r < cursor for r in relocations):
        raise ValueError("relocated pending event publication")


run = shared["run"]
instructions = shared["instructions"]
relocation_addresses = shared["relocation_addresses"]

SYMBOL = "libp2p_shell_event"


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
    publication(target, names, listing, relocations)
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
