#!/usr/bin/env python3
"""Compare linked SeenArgs instructions and portable caller frames with the reviewed images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

shared = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/verify/wake_at_linked_image.py"))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
LEAF = "libp2p_seen_args"
X86 = (
    (0, 7, "mov rax, qword ptr [rdi + 0x568]"),
    (7, 3, "mov qword ptr [rsi], rax"),
    (10, 7, "mov rax, qword ptr [rdi + 0x560]"),
    (17, 3, "shl rax"),
    (20, 3, "mov qword ptr [rdx], rax"),
    (23, 7, "mov rax, qword ptr [rdi + 0x558]"),
    (30, 3, "mov qword ptr [rcx], rax"),
    (33, 7, "mov qword ptr [r8], 0x60"),
    (40, 2, "xor eax, eax"),
    (42, 1, "ret"),
)

FIND = "libp2p_seen_find"
DROP = "libp2p_seen_drop_tail"

# Tail deletion rebases the two offsets. Lookup consumes them from its request.
FRAMES = {
    "arm64": (
        ("libp2p_seen_add", 256, 96, 80,
         "a9b07bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
         "aa1b03e0 910183e1 9101a3e2 9101c3e3 9101e3e4",
         "f942ff69 f943036a f942b36b eb0a0129 8b0b012a 9a8a2129 f94033e0 f9403be2 8b000360 8b020362 f9003be9 9101a3e1 91180363"),
        ("libp2p_seen_expire", 128, 96, 100,
         "a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb",
         "aa1b03e0 910183e1 9101a3e2 9101c3e3 9101e3e4",
         "f942ff69 f943036a f942b36b eb0a0129 8b0b012a 9a8a2129 f94033e0 f9403be2 8b000360 8b020362 f9003be9 9101a3e1 91180363"),
    ),
    "x86_64": (
        ("libp2p_seen_add", 200, 32, 68,
         "53 55 4154 4155 4156 4157 4881ecc8000000",
         "4c89ff 488d742420 488d542428 488d4c2430 4c8d442438",
         "498b87f8050000 492b8700060000 4889c1 48c1f93f 49238f60050000 4801c8 488b7c2420 488d742428 488b542430 4889442430 4c01ff 4c01fa 498d8f00060000"),
        ("libp2p_seen_expire", 72, 32, 91,
         "53 55 4154 4155 4156 4157 4883ec48",
         "4c89ff 488d742420 488d542428 488d4c2430 4c8d442438",
         "498b87f8050000 492b8700060000 4889c1 48c1f93f 49238f60050000 4801c8 488b7c2420 488d742428 488b542430 4889442430 4c01ff 4c01fa 498d8f00060000"),
    ),
    "riscv64": (
        ("libp2p_seen_add", 272, 112, 58,
         "716d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
         "8566 188c 18b0 0114 0138",
         "5f8cb283 600cb303 560cb383 406282b3 43f2d313 00737333 929a 7546 18ac 660a e116 9566 9666 600c8693"),
        ("libp2p_seen_expire", 144, 112, 72,
         "7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee",
         "8566 188c 18b0 0114 0138",
         "5f8cb283 600cb303 560cb383 406282b3 43f2d313 00737333 929a 7546 18ac 660a e116 9566 9666 600c8693"),
    ),
}


def call_target(operation):
    branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
    return int(branch[1], 16) if branch else None


def check_callers(runner, target, isa, leaf, nm, listing):
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, frame, slot, offset, prologue, setup, result in FRAMES[isa]:
        slots = tuple(range(slot, slot+32, 8))
        if slot % 8 or slot < 0 or slot+32 > frame:
            raise ValueError("invalid metadata stack slots")
        base = linked_address(runner, target, offset+4, nm, caller)
        start = positions[base]
        if [row[1] for row in listing[start:start + len(prologue.split())]] != prologue.split():
            raise ValueError(f"{runner}: unexpected frame for {caller}")
        address = linked_address(runner, target, 4, nm, DROP)
        expected[base+offset] = (caller, offset, result.split(), DROP, address, setup.split(), frame, slots)
    verifier = runpy.run_path(str(ROOT / "verification/seen-find/check-linked.py"))
    found = {}
    for symbol in verifier["PATHS"][isa]:
        metadata, _, _ = verifier["lookup_calls"](runner, target, isa, nm, listing, positions, symbol)
        found[linked_address(runner, target, 1, nm, symbol) + metadata["offset"]] = metadata
    calls = []
    for i, (address, _, operation) in enumerate(listing):
        if call_target(operation) != leaf:
            continue
        if address in found:
            metadata = found.pop(address)
            if metadata["target"] != LEAF or call_target(operation) != leaf:
                raise ValueError(f"{runner}: invalid lookup metadata edge")
            calls.append(dict(metadata, consumer="libp2p_seen_find"))
            continue
        site = expected.pop(address, None)
        if site is None:
            raise ValueError(f"{runner}: unexpected metadata call at {address:#x}")
        caller, offset, result, consumer, resolved, setup, frame, slots = site
        before = [row[1] for row in listing[i - len(setup):i]]
        after = [row[1] for row in listing[i + 1:i + 1 + len(result)]]
        if before != setup or after != result:
            raise ValueError(f"{runner}: {caller}+{offset:#x} has different argument or result bytes")
        if call_target(listing[i + 1 + len(result)][2]) != resolved:
            raise ValueError(f"{runner}: {caller} does not forward the metadata to {consumer}")
        calls.append({"caller": caller, "offset": offset, "frame": frame, "slots": slots,
                      "setup": before, "result": after, "consumer": consumer})
    if expected or found:
        raise ValueError(f"{runner}: missing metadata call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 SeenArgs decode differs: {decoded}")
    return len(decoded)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    options = parser.parse_args()
    os_name, isa = options.target.split("-", 1)
    runner = options.runner or ROOT / "build" / options.target / ("runner.exe" if os_name == "windows" else "runner")
    model = json.loads(options.model.read_text())
    if set(model) != {"arm64", "x86_64", "riscv64"}:
        raise ValueError("expected three checked SeenArgs instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: SeenArgs image differs at {leaf:#x}")
    listing = disassembly(runner, options.objdump, isa)
    result = {
        "target": options.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "calls": check_callers(runner, options.target, isa, leaf, options.nm, listing),
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86(listing, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
