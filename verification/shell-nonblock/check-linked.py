#!/usr/bin/env python3
"""Check the Windows nonblocking wrapper, native import and socket callers."""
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
SYMBOL = "libp2p_shell_nonblock"
NATIVE = "ioctlsocket"


def symbol(names, key):
    values = re.findall(rf"^([0-9a-fA-F]+) [TtR] {re.escape(key)}$", names, re.M)
    if len(values) != 1:
        raise ValueError(f"expected one defined {key}")
    return int(values[0], 16)


def import_slot(readobj, runner, expected, native=NATIVE):
    info = run(readobj, "--file-headers", "--coff-imports", str(runner))
    base = int(re.search(r"ImageBase: (0x[0-9a-fA-F]+)", info)[1], 16)
    slots = []
    for block in re.findall(r"Import \{([^}]*)\}", info):
        if re.search(r"^\s*Name: WS2_32\.dll\s*$", block, re.I | re.M):
            rva = int(re.search(r"ImportAddressTableRVA: (0x[0-9a-fA-F]+)", block)[1], 16)
            for index, entry in enumerate(re.findall(r"^\s*Symbol: (.*)$", block, re.M)):
                if entry.split(" (")[0] == native:
                    slots.append(base + rva + 8 * index)
    if slots != [expected]:
        raise ValueError(f"{runner}: the import does not identify WS2_32!{native}")


def thunk(isa, address, code):
    if isa == "x86_64":
        if len(code) != 6 or code[:2] != b"\xff\x25":
            raise ValueError("expected RIP-relative indirect jump through the IAT")
        return address + 6 + int.from_bytes(code[2:], "little", signed=True)
    page, load, branch = (int.from_bytes(code[i:i + 4], "little") for i in (0, 4, 8))
    if page & 0x9f00001f != 0x90000010 or load & 0xffc003ff != 0xf9400210 or branch != 0xd61f0200:
        raise ValueError("expected ADRP, LDR and BR through x16")
    delta = ((page >> 29) & 3) | (((page >> 5) & 0x7ffff) << 2)
    if delta >= 1 << 20:
        delta -= 1 << 21
    return (address & ~4095) + (delta << 12) + ((load >> 10) & 4095) * 8


def check(target, runner, objdump, nm, readobj, model, *, nested=False):
    system, isa = target.split("-", 1)
    names = run(nm, "--defined-only", str(runner))
    start = symbol(names, SYMBOL)
    if start != symbol(names, SYMBOL + "_probe"):
        raise ValueError("native probe must alias the production entry")
    entry = symbol(names, NATIVE)
    slot = symbol(names, "__imp_" + NATIVE)
    import_slot(readobj, runner, slot)
    relocations = shared["relocation_addresses"](system, runner, objdump, readobj)
    arm = isa == "arm64"
    raw = bytes(json.loads(model.read_text())[isa + ("-nonblock" if nested else "")])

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

    widths = [4] * 15 if arm else [4, 3, 5, 5, 9, 5, 2, 5, 2, 2, 4, 1]
    if code(start, widths) != raw:
        raise ValueError(f"{runner}: linked {SYMBOL} differs from the pinned model")
    call, size = (32, 4) if arm else (26, 5)
    if call_target(isa, start + call, raw[call:call + size]) != entry:
        raise ValueError("wrong native call target")
    if thunk(isa, entry, code(entry, [4, 4, 4] if arm else [6])) != slot:
        raise ValueError("native thunk does not resolve to the checked import")

    for name, a, x in (("accept_one", 72, 65), ("socket", 48, 42), ("udp_socket", 48, 42)):
        caller = symbol(names, "libp2p_shell_" + name) + (a if arm else x)
        if name == "accept_one":
            setup = ["f90033f3", "910183e0"] if arm else ["4889442430", "488d7c2430"]
        elif arm:
            setup = ["f9400be9", "f9000120", "9100040a",
                     "b400008a" if name == "socket" else "b40000ea", "aa0903e0"]
        else:
            setup = ["488b7c2420", "488907", "4883f8ff", "740a" if name == "socket" else "7416"]
        expected = b"".join(shared["instruction_bytes"](isa, op) for op in setup)
        site = code(caller - len(expected), [len(op) // 2 for op in setup] + [size])
        if site[:-size] != expected or call_target(isa, caller, site[-size:]) != start:
            raise ValueError(f"wrong socket buffer or nonblocking call from {name}")
    if nested:
        return start
    digest = hashlib.sha256(runner.read_bytes()).hexdigest()
    print(f"{target} {SYMBOL} {start:#x}..{start + len(raw):#x} sha256 {digest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=("windows-arm64", "windows-x86_64"))
    parser.add_argument("runner", type=Path)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--readobj", default="llvm-readobj")
    parser.add_argument("--model", type=Path, required=True)
    args = parser.parse_args()
    check(args.target, args.runner, args.objdump, args.nm, args.readobj, args.model)
