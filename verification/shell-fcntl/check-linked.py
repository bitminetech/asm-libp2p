#!/usr/bin/env python3
"""Check the Darwin descriptor control wrapper, fcntl import and both setter calls."""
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

run = shared["run"]
instructions = shared["instructions"]
SYMBOL = "libp2p_shell_fcntl"
NATIVE = "_fcntl"


def symbol(names, key):
    values = re.findall(rf"^([0-9a-fA-F]+) [TtR] {re.escape(key)}$", names, re.M)
    if len(values) != 1:
        raise ValueError(f"expected one defined {key}")
    return int(values[0], 16)


def imports(objdump, runner, native=NATIVE):
    table = run(objdump, "--macho", "--indirect-symbols", str(runner))
    section = None
    matches = {}
    for line in table.splitlines():
        header = re.search(r"Indirect symbols for \([^,]+,([^)]+)\)", line)
        if header:
            section = header[1]
        fields = line.split()
        if fields and fields[-1] == native:
            if section in matches:
                raise ValueError("ambiguous Darwin indirect symbol")
            matches[section] = int(fields[0], 16)
    entry = matches.pop("__stubs")
    slots = [matches[k] for k in ("__la_symbol_ptr", "__got") if k in matches]
    if len(slots) != 1:
        raise ValueError("expected one Darwin import pointer")
    return entry, slots[0]


def thunk(isa, address, code):
    if isa == "x86_64":
        if len(code) != 6 or code[:2] != b"\xff\x25":
            raise ValueError("expected RIP-relative indirect jump through the import pointer")
        return address + 6 + int.from_bytes(code[2:], "little", signed=True)
    page, load, branch = (int.from_bytes(code[i:i + 4], "little") for i in (0, 4, 8))
    if page & 0x9f00001f != 0x90000010 or load & 0xffc003ff != 0xf9400210 or branch != 0xd61f0200:
        raise ValueError("expected ADRP, LDR and BR through x16")
    delta = ((page >> 29) & 3) | (((page >> 5) & 0x7ffff) << 2)
    if delta >= 1 << 20:
        delta -= 1 << 21
    return (address & ~4095) + (delta << 12) + ((load >> 10) & 4095) * 8


def check(target, runner, objdump, nm, readobj, model, shell_object, *, nested=False):
    system, isa = target.split("-", 1)
    names = run(nm, "--defined-only", str(runner))
    probe = "_" + SYMBOL + "_probe"
    start = symbol(names, probe)
    obj = run(nm, "--defined-only", str(shell_object))
    if symbol(obj, SYMBOL) != symbol(obj, probe):
        raise ValueError("native probe must alias the production entry")
    prepare = start + symbol(obj, "libp2p_shell_prepare") - symbol(obj, SYMBOL)
    entry, slot = imports(objdump, runner)
    relocations = shared["relocation_addresses"](system, runner, objdump, readobj)
    arm = isa == "arm64"
    raw = bytes(json.loads(model.read_text())[isa + ("-fcntl" if nested else "")])

    def code(at, widths):
        end = at + sum(widths)
        listing = run(objdump, "-dr", f"--start-address={at:#x}",
                      f"--stop-address={end:#x}", str(runner))
        if re.search(r"\bIMAGE_REL_[A-Z0-9_]+\b", listing):
            raise ValueError("unresolved text relocation")
        rows = list(instructions(listing, isa))
        if [len(data) for _, data, _, _ in rows] != widths:
            raise ValueError(f"{runner}: instruction boundaries changed at {at:#x}")
        if any(at < p + 8 and p < end for p in relocations):
            raise ValueError("runtime relocation overlaps verified code")
        data = bytearray()
        for pc, octets, _, _ in rows:
            if pc != at + len(data):
                raise ValueError("noncontiguous code")
            data.extend(octets)
        return bytes(data)

    widths = [4] * 15 if arm else [4, 4, 3, 3, 3, 2, 5, 2, 4, 3, 2, 4, 1]
    if code(start, widths) != raw:
        raise ValueError(f"{runner}: linked {SYMBOL} differs from the pinned model")
    call, size = (28, 4) if arm else (19, 5)
    veneer = start + len(raw)
    if call_target(isa, start + call, raw[call:call + size]) != veneer:
        raise ValueError("wrong native call target")
    jump = code(veneer, [size])
    if arm:
        delta = int.from_bytes(jump, "little") - 0x14000000
        if not 0 <= delta < 1 << 26:
            raise ValueError("expected B to fcntl stub")
        dest = veneer + 4 * (delta if delta < 1 << 25 else delta - (1 << 26))
    else:
        if jump[0] != 0xe9:
            raise ValueError("expected JMP to fcntl stub")
        dest = veneer + 5 + int.from_bytes(jump[1:], "little", signed=True)
    if dest != entry or thunk(isa, entry, code(entry, [4, 4, 4] if arm else [6])) != slot:
        raise ValueError("Darwin veneer does not resolve to fcntl")

    if prepare != symbol(names, "_libp2p_shell_prepare_probe"):
        raise ValueError("unexpected fcntl to prepare entry mapping")
    for first in (True, False):
        if arm:
            caller = prepare + (28 if first else 52)
            args = ["a90007e0", "aa0103e3", "91002001", "91004002"] if first else [
                "a9400fe0", "f9400069", "b5000209", "91006001", "91008002"]
            load = ["a9400fe0", "f9400069"]
        else:
            caller = prepare + (24 if first else 54)
            args = ["48893c24", "4889742408", "4889f1", "488d7708", "488d5710"] if first else [
                "488b3c24", "488b4c2408", "488b01", "4885c0", "7544", "488d7718", "488d5720"]
            load = ["488b3c24", "488b4c2408", "488b01"]
        expected = b"".join(shared["instruction_bytes"](isa, op) for op in args)
        site = code(caller - len(expected), [len(op) // 2 for op in args] + [size])
        if site[:-size] != expected or call_target(isa, caller, site[-size:]) != start:
            raise ValueError("wrong buffer arguments or setter call from prepare")
        if code(caller + size, [len(op) // 2 for op in load]) != b"".join(
                shared["instruction_bytes"](isa, op) for op in load):
            raise ValueError("prepare does not consume the fcntl result")
    if nested:
        return start
    digest = hashlib.sha256(runner.read_bytes()).hexdigest()
    print(f"{target} {SYMBOL} {start:#x}..{start + len(raw):#x} sha256 {digest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=("macos-arm64", "macos-x86_64"))
    parser.add_argument("runner", type=Path)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--readobj", default="llvm-readobj")
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--shell-object", type=Path, required=True)
    args = parser.parse_args()
    check(args.target, args.runner, args.objdump, args.nm, args.readobj, args.model, args.shell_object)
