#!/usr/bin/env python3
"""Check the socket constructors, their setup calls, named imports and production callers."""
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
mac = runpy.run_path(str(root / "verification/shell-prepare/check-linked.py"))
win = runpy.run_path(str(root / "verification/shell-nonblock/check-linked.py"))
reset = runpy.run_path(str(root / "verification/shell-no-connreset/check-linked.py"))
symbol = win["symbol"]
LAYOUTS = {
    ('macos-arm64', False): ([4] * 30, [24, 56, 72, 104]),
    ('macos-arm64', True): ([4] * 30, [24, 56, 72, 104]),
    ('macos-x86_64', False): ([4, 4, 3, 5, 2, 5, 3, 4, 3, 4, 2, 4, 5, 4, 4, 3, 2, 5, 2, 3, 4, 3, 3, 4, 2, 5, 2, 4, 1], [18, 43, 61, 87]),
    ('macos-x86_64', True): ([4, 4, 3, 5, 2, 5, 3, 4, 3, 4, 2, 4, 5, 4, 4, 3, 2, 5, 2, 3, 4, 3, 3, 4, 2, 5, 2, 4, 1], [18, 43, 61, 87]),
    ('windows-arm64', False): ([4] * 26, [24, 48, 56, 88]),
    ('windows-arm64', True): ([4] * 29, [24, 48, 60, 68, 100]),
    ('windows-x86_64', False): ([4, 5, 3, 5, 6, 5, 5, 3, 4, 2, 5, 3, 2, 5, 2, 3, 5, 3, 3, 4, 2, 5, 2, 4, 1], [23, 42, 52, 79]),
    ('windows-x86_64', True): ([4, 5, 3, 5, 6, 5, 5, 3, 4, 2, 5, 3, 2, 5, 5, 2, 5, 2, 3, 5, 3, 3, 4, 2, 5, 2, 4, 1], [23, 42, 57, 64, 91]),
}


def check(target, runner, objdump, nm, readobj, model, shell_object, udp):
    system, isa = target.split("-", 1)
    arm = isa == "arm64"
    darwin = system == "macos"
    names = run(nm, "--defined-only", str(runner))
    key = "libp2p_shell_" + ("udp_socket" if udp else "socket")
    prefix = "_" if darwin else ""
    probe = prefix + key + "_probe"
    start = symbol(names, probe)
    args = (target, runner, objdump, nm, readobj, model)
    if darwin:
        obj = run(nm, "--defined-only", str(shell_object))
        if symbol(obj, key) != symbol(obj, probe):
            raise ValueError("probe entry mismatch")
        setup = mac["check"](*args, shell_object, nested=True)
    else:
        if symbol(names, key) != start:
            raise ValueError("probe entry mismatch")
        setup = win["check"](*args, nested=True)
    relocations = shared["relocation_addresses"](system, runner, objdump, readobj)
    raw = bytes(json.loads(model.read_text())[target])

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

    widths, calls = LAYOUTS[target, udp]
    if code(start, widths) != raw:
        raise ValueError(f"{runner}: linked {key} differs from the pinned model")
    size = 4 if arm else 5

    def destination(index):
        offset = calls[index]
        return call_target(isa, start + offset, raw[offset:offset + size])

    if destination(1) != setup:
        raise ValueError("wrong descriptor setup target")
    if udp and not darwin and destination(2) != reset["check"](*args, nested=True):
        raise ValueError("wrong reset suppression target")
    native = ("_socket", "___error", "_close") if darwin else ("socket", "WSAGetLastError", "closesocket")
    for index, api in enumerate(native):
        dest = destination((0, -2, -1)[index])
        if darwin:
            entry, slot = mac["callee"]["imports"](objdump, runner, api)
            veneer = start + len(raw) + size * index
            if dest != veneer:
                raise ValueError(f"wrong {api} veneer")
            jump = code(veneer, [size])
            if arm:
                delta = int.from_bytes(jump, "little") - 0x14000000
                if not 0 <= delta < 1 << 26:
                    raise ValueError(f"expected B to {api} stub")
                dest = veneer + 4 * (delta if delta < 1 << 25 else delta - (1 << 26))
            else:
                if jump[0] != 0xe9:
                    raise ValueError(f"expected JMP to {api} stub")
                dest = veneer + 5 + int.from_bytes(jump[1:], "little", signed=True)
            thunk = mac["thunk"]
        else:
            entry = symbol(names, api)
            slot = symbol(names, "__imp_" + api)
            win["import_slot"](readobj, runner, slot, api)
            thunk = win["thunk"]
        if dest != entry or thunk(isa, entry, code(entry, [4, 4, 4] if arm else [6])) != slot:
            raise ValueError(f"unresolved {api} boundary")

    if darwin:
        callers = [("bind", 132, 142)] if udp else [("listen", 136, 137), ("perform", 212, 229)]
        inputs = (["f90033e0", "d2800089", "d280008a", "a906abe9", "d2800049", "d280002a",
                   "a907abe9", "910183e0"] if arm else
                  ["48897c2430", "48c744243804000000", "48c744244004000000", "48c744244802000000",
                   "48c744245001000000", "488d7c2430"])
        load = "f94033e0" if arm else "488b442430"
    else:
        callers = [("bind", 108, 103)] if udp else [("listen", 112, 98), ("perform", 192, 193)]
        inputs = ["f90033e0", "910183e0"] if arm else ["48893c24", "4889e7"]
        load = "f94033e0" if arm else "488b0424"
    expected = b"".join(shared["instruction_bytes"](isa, op) for op in inputs)
    for name, a, x in callers:
        pos = symbol(names, prefix + "libp2p_shell_" + name) + (a if arm else x)
        site = code(pos - len(expected), [len(op) // 2 for op in inputs] + [size])
        if site[:-size] != expected or call_target(isa, pos, site[-size:]) != start:
            raise ValueError(f"wrong resource context from {name}")
        if code(pos + size, [len(load) // 2]) != shared["instruction_bytes"](isa, load):
            raise ValueError(f"wrong result load in {name}")
    digest = hashlib.sha256(runner.read_bytes()).hexdigest()
    print(f"{target} {key} {start:#x}..{start + len(raw):#x} sha256 {digest}")


def main(udp=False):
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=sorted({key[0] for key in LAYOUTS}))
    parser.add_argument("runner", type=Path)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--readobj", default="llvm-readobj")
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--shell-object", type=Path)
    args = parser.parse_args()
    check(args.target, args.runner, args.objdump, args.nm, args.readobj, args.model, args.shell_object, udp)


if __name__ == "__main__":
    main()
