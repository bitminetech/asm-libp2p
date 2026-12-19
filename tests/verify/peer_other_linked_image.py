#!/usr/bin/env python3
"""Compare linked peer connection search instructions and original caller setup and continuations with the reviewed images."""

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
LEAF = "libp2p_peer_other"
# Each sequence binds stack allocation, excluded-slot production, call setup,
# outcome load, zero test and native-address reconstruction to the linked code.
CALLERS = {
    "arm64": {
        "libp2p_conn_teardown": ('a9b17bfd', 452, 'f9400883 b100047f 54000920 92800005 f9000885 f90023e3 f9401be6 f90027e6 d2801705 9b057c63 f9429805 8b050063 8b000063 f9001fe3 f9400465 d280d207 9b077ca5 f9428807 8b0700a5 eb0600bf 54000b01 910103e1 910143e2', 'f9402be3 f100007f 540003a0 f9400be0 f9401fe4 f9428805 aa0303e6 cb0500c6 d283f645 f2b63f65 f2c00025 9b057cc6 d36590c6 d360fcc6 f9000486 8b000063 f9400465 924000a5 f9402486 927ff8c6 aa0500c6 f9002486 f9401865 f9003085 f9401c65 f9003485 f9401065 f9003885 910103e1'),
        "libp2p_on_disconnect": ('a9ba7bfd', 116, 'f9401be4 f100009f 54000420 f9400be0 8b000084 f9400484 d280d205 9b057c84 f9428805 8b050084 f90027e4 f9401fe1 f9400025 d3607ca5 d360fca5 f90023e5 d28000e5 f90017e5 f9400be0 910103e1 910143e2', 'f9402be4 f100009f 54000041 f94027e4 f9001be4 f9400be0 9100a3e1 f9400fe2 f94013e3'),
        "libp2p_peer_bind": ("a9ae7bfd", 344,
            "cb1b02ac a90633f6 aa1b03e0 910183e1 9101c3e2",
            'f9403be0 b4000160 8b000360'),
    },
    "riscv64": {
        "libp2p_conn_teardown": ('f1010113', 448, '01073683 fff00293 12568063 fff00793 00f73823 04d13023 03013803 05013423 0b800793 02f686b3 53053783 00f686b3 00a686b3 02d13c23 0086b783 69000893 031787b3 51053883 011787b3 15079a63 04010593 05010613', '05013683 06068c63 01013503 03813703 51053783 00068813 40f80833 000d97b7 fd978793 00d79793 fb278793 02f80833 01b81813 02085813 01073423 00a686b3 0086b783 0017f793 04873803 ffe87813 00f86833 05073423 0306b783 06f73023 0386b783 06f73423 0206b783 06f73823 04010593'),
        "libp2p_on_disconnect": ('fa010113', 112, '03013703 06070e63 01013503 00a70733 00873703 69000793 02f70733 51053783 00f70733 04e13423 03813583 0005b783 02079793 0207d793 04f13023 00700793 02f13423 01013503 04010593 05010613', '05013703 00071463 04813703 02e13823 01013503 02810593 01813603 02013683'),
        "libp2p_peer_bind": ("7169", 282,
            "41998e33 f8d2 fcf2 8566 188c 0110",
            '650a c105 9566'),
    },
    "x86_64": {
        "libp2p_conn_teardown": ('4881ecf8000000', 585, '498b4810 4883f9ff 0f8449010000 49c7c1ffffffff 4d894810 48894c2440 4c8b542430 4c89542448 49c7c1b8000000 490fafc9 4c8b8f30050000 4c01c9 4801f9 48894c2438 4c8b4908 49c7c390060000 4d0fafcb 4c8b9f10050000 4d01d9 4d39d1 0f857e010000 488d742440 488d542450', '488b4c2450 4883f900 7472 488b7c2410 4c8b442438 4c8b8f10050000 4989ca 4d29ca 49b9b21ffbb101000000 4d0fafd1 49c1e21b 49c1ea20 4d895008 4801f9 4c8b4908 4983e101 4d8b5048 4983e2fe 4d09ca 4d895048 4c8b4930 4d894860 4c8b4938 4d894868 4c8b4920 4d894870 488d742440'),
        "libp2p_on_disconnect": ('4883ec68', 135, '4c8b442430 4983f800 0f8494000000 488b7c2410 4901f8 4d8b4008 49c7c190060000 4d0fafc1 4c8b8f10050000 4d01c8 4c89442448 488b742438 4c8b0e 49c1e120 49c1e920 4c894c2440 49c7c107000000 4c894c2428 488b7c2410 488d742440 488d542450', '4c8b442450 4983f800 7505 4c8b442448 4c89442430 488b7c2410 488d742428 488b542418 488b4c2420'),
        "libp2p_peer_bind": ("4881ece8000000", 457,
            "4c89e0 4c29f8 4c896c2420 4889442428 4c89ff 488d742420 488d542430",
            '488b442430 4885c0 742f 4c01f8'),
    },
}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    for owner, (allocation, offset, prefix, suffix) in CALLERS[isa].items():
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" and owner not in ("libp2p_conn_teardown", "libp2p_on_disconnect") else 0)
        if listing[alloc_index][1] != allocation:
            raise ValueError(f"{runner}: {owner} changed stack allocation")
        expected[base + offset] = (owner, offset, prefix.split(), suffix.split())

    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected peer connection search call at {address:#x}")
        owner, offset, prefix, suffix = expected.pop(address)
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} changed argument or result bytes")
        calls.append({"caller": owner, "offset": offset,
                      "setup": before, "continuation": after})
    if expected:
        raise ValueError(f"{runner}: missing peer connection search call edges {sorted(expected)}")
    return calls


# Intel syntax normalized to offsets within the linked symbol.
X86_DECODE = (
    (0, 7, "mov rax, qword ptr [rdi + 0x510]"),
    (7, 7, "mov rcx, qword ptr [rdi + 0x518]"),
    (14, 3, "mov r8, qword ptr [rsi]"),
    (17, 4, "mov r9, qword ptr [rsi + 0x8]"),
    (21, 3, "test rcx, rcx"),
    (24, 2, "je +58"),
    (26, 3, "cmp rax, r9"),
    (29, 2, "je +47"),
    (31, 5, "cmp dword ptr [rdi + rax + 0x4], 0x6"),
    (36, 2, "jne +47"),
    (38, 5, "cmp r8, qword ptr [rdi + rax + 0x10]"),
    (43, 2, "jne +47"),
    (45, 2, "jmp +60"),
    (47, 6, "add rax, 0x690"),
    (53, 3, "dec rcx"),
    (56, 2, "jmp +21"),
    (58, 2, "xor eax, eax"),
    (60, 3, "mov qword ptr [rdx], rax"),
    (63, 2, "xor eax, eax"),
    (65, 1, "ret"),
)


def check_x86(listing, leaf, size):
    decoded = []
    for address, encoding, op in listing:
        if not leaf <= address < leaf + size:
            continue
        branch = re.match(r"^(jne|je|jmp) (0x[0-9a-f]+)(?: |$)", op)
        if branch:
            op = f"{branch[1]} +{int(branch[2], 16) - leaf}"
        op = op.split(" #", 1)[0].split(" ;", 1)[0].strip()
        decoded.append((address - leaf, len(encoding) // 2, op))
    if tuple(decoded) != X86_DECODE:
        raise ValueError(f"x86 peer connection search decode differs: {decoded}")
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
        raise ValueError("expected three checked peer connection search instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: peer connection search image differs at {leaf:#x}")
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
