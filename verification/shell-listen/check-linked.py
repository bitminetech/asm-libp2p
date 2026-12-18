#!/usr/bin/env python3
"""Check the linked TCP socket setup, binding and listening, address conversion and native imports."""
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
symbol = win["symbol"]

LAYOUTS = {
    "linux-arm64": ([4] * 99, [100, 148, 192, 208, 228, 252, 288, 312, 364]),
    "linux-x86_64": ([1, 1, 2, 2, 2, 2, 7, 3, 3, 3, 2, 4, 5, 5, 5, 5, 6, 5, 6, 5, 5, 2, 5, 3, 5, 2, 5, 2, 3, 6, 3, 12, 3, 5, 5, 8, 6, 5, 2, 4, 2, 12, 3, 5, 5, 8, 6, 5, 2, 3, 5, 8, 5, 3, 5, 8, 5, 2, 3, 2, 3, 5, 5, 2, 3, 2, 12, 3, 5, 8, 5, 2, 3, 2, 5, 8, 5, 5, 4, 5, 4, 4, 2, 3, 3, 2, 3, 3, 3, 5, 2, 4, 2, 7, 2, 2, 2, 2, 1, 1, 1], [101, 159, 211, 229, 255, 275, 315, 340, 386]),
    "linux-riscv64": ([4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 2, 2, 4, 4, 2, 2, 4, 2, 2, 4, 4, 2, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 4, 2, 4, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 4, 4], [86, 114, 144, 160, 180, 200, 232, 252, 308]),
    "macos-arm64": ([4] * 99, [116, 164, 204, 220, 236, 256, 288, 312, 352, 364]),
    "macos-x86_64": ([1, 1, 2, 2, 2, 2, 7, 3, 3, 3, 2, 4, 5, 5, 5, 5, 6, 5, 6, 5, 5, 2, 5, 3, 5, 9, 9, 9, 9, 5, 5, 5, 3, 6, 3, 12, 3, 5, 5, 8, 6, 5, 4, 2, 12, 3, 5, 5, 8, 6, 5, 3, 5, 8, 5, 3, 5, 8, 5, 2, 2, 3, 5, 5, 2, 2, 12, 3, 5, 8, 5, 2, 2, 5, 8, 5, 5, 4, 5, 4, 4, 2, 3, 3, 2, 5, 3, 3, 5, 4, 2, 7, 2, 2, 2, 2, 1, 1, 1], [135, 196, 246, 267, 288, 305, 342, 369, 401, 412]),
    "windows-arm64": ([4] * 93, [92, 140, 180, 196, 212, 232, 264, 288, 328, 340]),
    "windows-x86_64": ([1, 1, 2, 2, 2, 2, 7, 3, 3, 3, 2, 4, 5, 5, 5, 5, 6, 5, 6, 5, 5, 2, 5, 3, 4, 3, 5, 4, 3, 6, 3, 12, 3, 5, 6, 8, 9, 5, 4, 2, 12, 3, 5, 6, 8, 9, 5, 3, 5, 8, 5, 3, 5, 8, 5, 2, 2, 3, 5, 5, 2, 2, 12, 3, 5, 8, 5, 2, 2, 5, 8, 5, 5, 4, 5, 4, 4, 2, 3, 3, 2, 5, 3, 3, 5, 4, 2, 7, 2, 2, 2, 2, 1, 1, 1], [96, 160, 214, 235, 256, 273, 310, 337, 369, 380]),
}


def check(target, runner, objdump, nm, readobj, model, shell_object):
    system, isa = target.split("-", 1)
    arm = isa == "arm64"
    darwin = system == "macos"
    names = run(nm, "--defined-only", str(runner))
    key = "libp2p_shell_listen"
    prefix = "_" if darwin else ""
    start = symbol(names, prefix + key)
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

    widths, offsets = LAYOUTS[target]
    if code(start, widths) != raw:
        raise ValueError(f"{runner}: linked {key} differs from the pinned model")
    size = 5 if isa == "x86_64" else 4
    # The Linux kernel takes socket and option requests directly. Other
    # targets use the verified constructor and imported socket services.
    helpers = {3: "sockaddr", 7: "address"}
    if system != "linux":
        helpers[0] = "socket"
    for index, name in helpers.items():
        at = offsets[index]
        callee = symbol(names, prefix + "libp2p_shell_" + name + "_probe")
        if call_target(isa, start + at, raw[at:at + size]) != callee:
            raise ValueError(f"wrong shell_{name} target")
    if system == "linux":
        trap = bytes.fromhex({"arm64": "010000d4", "riscv64": "73000000", "x86_64": "0f05"}[isa])
        for index, offset in enumerate(offsets):
            if index not in helpers and not raw[offset:].startswith(trap):
                raise ValueError(f"wrong kernel boundary at {offset}")
    services = [(1, "setsockopt"), (2, "setsockopt"),
                (4, "bind"), (5, "listen"), (6, "getsockname"),
                (8, "__error" if darwin else "WSAGetLastError"),
                (9, "close" if darwin else "closesocket")]
    veneers = list(dict.fromkeys(name for _, name in services))
    for index, name in services if system != "linux" else ():
        api = prefix + name
        offset = offsets[index]
        dest = call_target(isa, start + offset, raw[offset:offset + size])
        if darwin:
            entry, slot = mac["callee"]["imports"](objdump, runner, api)
            veneer = start + len(raw) + size * veneers.index(name)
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

    digest = hashlib.sha256(runner.read_bytes()).hexdigest()
    print(f"{target} {key} {start:#x}..{start + len(raw):#x} sha256 {digest}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=sorted({key for key in LAYOUTS}))
    parser.add_argument("runner", type=Path)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    parser.add_argument("--readobj", default="llvm-readobj")
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--shell-object", type=Path)
    args = parser.parse_args()
    check(args.target, args.runner, args.objdump, args.nm, args.readobj, args.model, args.shell_object)


if __name__ == "__main__":
    main()
