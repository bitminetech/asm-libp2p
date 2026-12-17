#!/usr/bin/env python3
"""Check the Darwin socket preparation, nested setters, socket option and all three callers."""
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
SYMBOL = "libp2p_shell_prepare"
NATIVE = "_setsockopt"


callee = runpy.run_path(str(root / "verification/shell-fcntl/check-linked.py"))
symbol = callee["symbol"]
thunk = callee["thunk"]


def check(target, runner, objdump, nm, readobj, model, shell_object, *, nested=False):
    system, isa = target.split("-", 1)
    names = run(nm, "--defined-only", str(runner))
    probe = "_" + SYMBOL + "_probe"
    start = symbol(names, probe)
    obj = run(nm, "--defined-only", str(shell_object))
    if symbol(obj, SYMBOL) != symbol(obj, probe):
        raise ValueError("native probe must alias the production entry")
    setter = callee["check"](target, runner, objdump, nm, readobj, model, shell_object, nested=True)
    if setter != start - (64 if isa == "arm64" else 48):
        raise ValueError("wrong placement of fcntl relative to prepare")
    entry, slot = callee["imports"](objdump, runner, NATIVE)
    relocations = shared["relocation_addresses"](system, runner, objdump, readobj)
    arm = isa == "arm64"
    raw = bytes(json.loads(model.read_text())[isa + ("-prepare" if nested else "")])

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

    widths = [4] * 30 if arm else [4, 4, 5, 3, 4, 4, 5, 4, 5, 3, 3, 2, 4, 4, 5, 4, 5, 3, 3, 2, 4, 3, 5, 5, 6, 5, 2, 5, 3, 2, 4, 1]
    if code(start, widths) != raw:
        raise ValueError(f"{runner}: linked {SYMBOL} differs from the pinned model")
    call, size = (88, 4) if arm else (99, 5)
    veneer = start + len(raw)
    if call_target(isa, start + call, raw[call:call + size]) != veneer:
        raise ValueError("wrong native call target")
    jump = code(veneer, [size])
    if arm:
        delta = int.from_bytes(jump, "little") - 0x14000000
        if not 0 <= delta < 1 << 26:
            raise ValueError("expected B to setsockopt stub")
        dest = veneer + 4 * (delta if delta < 1 << 25 else delta - (1 << 26))
    else:
        if jump[0] != 0xe9:
            raise ValueError("expected JMP to setsockopt stub")
        dest = veneer + 5 + int.from_bytes(jump[1:], "little", signed=True)
    if dest != entry or thunk(isa, entry, code(entry, [4, 4, 4] if arm else [6])) != slot:
        raise ValueError("Darwin veneer does not resolve to setsockopt")

    if arm:
        args = ["f90033e0", "d2800089", "d280008a", "a906abe9", "d2800049", "d280002a",
                "a907abe9", "910183e0", "910223e1"]
        load = "f94047e0"
    else:
        args = ["4889442430", "48c744243804000000", "48c744244004000000", "48c744244802000000",
                "48c744245001000000", "488d7c2430", "488d742458"]
        load = "488b442458"
    for name, a, x in (("accept_one", 100, 103), ("socket", 56, 43), ("udp_socket", 56, 43)):
        addr = start + symbol(obj, "libp2p_shell_" + name) - symbol(obj, SYMBOL)
        caller = addr + (a if arm else x)
        if name == "accept_one":
            setup, result = args, [load]
        elif arm:
            setup = ["f9400be9", "f9000120", "9100040a", "b40000ea", "aa0903e0", "9100a121"]
            result = ["f9400be9", "f940152a"]
        else:
            setup = ["488b3c24", "488907", "4883f8ff", "7416", "488d7728"]
            result = ["488b3c24", "488b4728"]
        expected = b"".join(shared["instruction_bytes"](isa, op) for op in setup)
        site = code(caller - len(expected), [len(op) // 2 for op in setup] + [size])
        if site[:-size] != expected or call_target(isa, caller, site[-size:]) != start:
            raise ValueError(f"wrong preparation inputs from {name}")
        if code(caller + size, [len(op) // 2 for op in result]) != b"".join(
                shared["instruction_bytes"](isa, op) for op in result):
            raise ValueError(f"wrong native result load from {name}")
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
