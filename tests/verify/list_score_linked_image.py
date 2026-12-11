#!/usr/bin/env python3
"""Compare linked ListScore instructions and portable caller frames with the reviewed images."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

shared = runpy.run_path(str(Path(__file__).with_name("wake_at_linked_image.py")))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
LEAF = "libp2p_list_score"
X86 = (
    (0, 3, "mov rsi, qword ptr [rsi]"),
    (3, 3, "mov eax, dword ptr [rdi + 4*rsi]"),
    (6, 7, "imul rax, rax, 0xb8"),
    (13, 7, "add rax, qword ptr [rdx + 0x530]"),
    (20, 3, "add rax, rdx"),
    (23, 7, "mov rax, qword ptr [rax + 0xa0]"),
    (30, 3, "mov qword ptr [rcx], rax"),
    (33, 2, "xor eax, eax"),
    (35, 1, "ret"),
)
SORT = "libp2p_sort_score"
MESH = "libp2p_mesh_maintain"

# The prologues identify the caller frame and the windows check the explicit
# state and stack pointers, the original score's dedicated slot, and its use
# alongside the comparison score after the inner call.
FRAMES = {
    "x86_64": {
        SORT: ("53 55 4154 4155 4156 4157 4883ec48", 72, (
            (56, 40, 32, "4c89642428 4889df 488d742428 4c89fa 488d4c2420", "4c892424"),
            (99, 40, 48, "488d70ff 4889742428 4889df 488d742428 4c89fa 488d4c2430",
             "f20f10442430 660f2e442420"),
        )),
        MESH: ("53 55 4154 4155 4156 4157 4883ec68", 104, (
            (862, 80, 88, "48d1e8 4889442450 4c89e7 488d742450 4c89fa 488d4c2458",
             "f20f10442458 f2410f108fc0030000 660f2ec1"),
        )),
    },
    "arm64": {
        SORT: ("a9b87bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 128, (
            (72, 96, 112, "f90033f5 aa1303e0 910183e1 aa1b03e2 9101c3e3", "aa1503f7"),
            (108, 96, 104, "d10006e9 f90033e9 aa1303e0 910183e1 aa1b03e2 9101a3e3",
             "fd4037e0 fd403bf0 1e702000"),
        )),
        MESH: ("a9b67bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 160, (
            (716, 144, 152, "d341fec9 f9004be9 aa1503e0 910243e1 aa1b03e2 910263e3",
             "fd404ff0 fd41e361 1e612200"),
        )),
    },
    "riscv64": {
        SORT: ("7175 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 144, (
            (58, 112, 128, "f8ce 8526 188c 8666 0114", "8ace"),
            (82, 112, 120, "fffa8293 f896 8526 188c 8666 18b4", "3566 200a a2a002d3"),
        )),
        MESH: ("7171 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 176, (
            (534, 160, 168, "001a5293 f116 854e 110c 8666 1134", "302a 3c0cb587 a20582d3"),
        )),
    },
}


def check_callers(runner, target, isa, leaf, nm, listing):
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, (prologue, frame, sites) in FRAMES[isa].items():
        base = linked_address(runner, target, max(site[0] for site in sites) + 1, nm, caller)
        start = positions[base]
        encoded = prologue.split()
        if [row[1] for row in listing[start:start + len(encoded)]] != encoded:
            raise ValueError(f"{runner}: unexpected frame for {caller}")
        for offset, index_slot, output_slot, setup, suffix in sites:
            slots = (index_slot, output_slot)
            if not all(slot % 8 == 0 and 0 <= slot <= frame - 8 for slot in slots) or len(set(slots)) != 2:
                raise ValueError(f"{caller}: invalid lookup stack slots")
            expected[base + offset] = (
                caller, offset, frame, index_slot, output_slot, setup.split(), suffix.split()
            )
    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        site = expected.pop(address, None)
        if site is None:
            raise ValueError(f"{runner}: unexpected list score call at {address:#x}")
        caller, offset, frame, index_slot, output_slot, setup, suffix = site
        before = [row[1] for row in listing[index - len(setup):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != setup or after != suffix:
            raise ValueError(f"{runner}: {caller}+{offset:#x} has different argument or result bytes")
        calls.append({"caller": caller, "offset": offset, "frame": frame,
                      "index_slot": index_slot, "output_slot": output_slot, "setup": before, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing list score call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 ListScore decode differs: {decoded}")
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
        raise ValueError("expected three checked ListScore instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: ListScore image differs at {leaf:#x}")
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
