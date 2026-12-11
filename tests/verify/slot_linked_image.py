#!/usr/bin/env python3
"""Compare linked Slot instructions and portable caller frames with the reviewed images."""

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
LEAF = "libp2p_slot"
CALLERS = ("libp2p_conn", "libp2p_stream", "libp2p_peer", "libp2p_pend")

X86 = (
    (0, 3, "mov r8, qword ptr [rdx]"),
    (3, 3, "mov r9d, r8d"),
    (6, 2, "xor eax, eax"),
    (8, 4, "cmp r9, qword ptr [rsi + 0x8]"),
    (12, 2, "jae +44"),
    (14, 5, "imul r9, qword ptr [rsi + 0x10]"),
    (19, 3, "add r9, qword ptr [rsi]"),
    (22, 4, "mov r10, qword ptr [rdi + r9]"),
    (26, 4, "shr r8, 0x20"),
    (30, 3, "cmp r10d, r8d"),
    (33, 2, "jne +44"),
    (35, 4, "shr r10, 0x20"),
    (39, 2, "je +44"),
    (41, 3, "mov rax, r9"),
    (44, 3, "mov qword ptr [rcx], rax"),
    (47, 2, "xor eax, eax"),
    (49, 1, "ret"),
)

# Prefixes include every saved register, local data write, and pointer passed to
# Slot. The suffix checks the offset-to-pointer conversion and full stack unwind.
X86_PROLOGUE = "53 55 4154 4155 4156 4157 4883ec58 48897c2438"
ARM_PROLOGUE = "a9b77bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9003fe0"
RV_PROLOGUE = ("7135 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea "
               "f0ee e52a")

FRAMES = {
    "x86_64": (
        70, 144, (32, 56, 64), X86_PROLOGUE,
        ("498b8710050000 4889442420 498b8718050000 4889442428 48c744243090060000",
         "498b8720050000 4889442420 498b8728050000 4889442428 48c744243070010000",
         "498b8730050000 4889442420 498b8738050000 4889442428 48c7442430b8000000",
         "498b8790050000 4889442420 498b8798050000 4889442428 48c744243060000000"),
        "4c89ff 488d742420 488d542438 488d4c2440",
        "488b442440 4d8d0407 4885c0 490f45c0",
        "4885c0 740a 31c9 83780401 480f45c1",
        "4883c458 415f 415e 415d 415c 5d 5b c3",
    ),
    "arm64": (
        68, 144, (96, 120, 128), ARM_PROLOGUE,
        ("f9428b64 f9428f65 a90617e4 d280d204 f9003be4",
         "f9429364 f9429765 a90617e4 d2802e04 f9003be4",
         "f9429b64 f9429f65 a90617e4 d2801704 f9003be4",
         "f942cb64 f942cf65 a90617e4 d2800c04 f9003be4"),
        "aa1b03e0 910183e1 9101e3e2 910203e3",
        "f94043e0 8b000364 f100001f 9a9f1080",
        "b4000080 b9400409 7100053f 9a9f0000",
        "a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8c97bfd d65f03c0",
    ),
    "riscv64": (
        56, 160, (112, 136, 144), RV_PROLOGUE,
        ("510cb283 f896 518cb283 fc96 69000293 e116",
         "520cb283 f896 528cb283 fc96 17000293 e116",
         "530cb283 f896 538cb283 fc96 0b800293 e116",
         "590cb283 f896 598cb283 fc96 06000293 e116"),
        "8566 188c 0130 0914",
        "654a c111 9566",
        "c519 00452283 4305 00628363 4501",
        "6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 610d 8082",
    ),
}


# Conn delegates with explicit state, handle and result, and forwards the
# checked Slot status. The caller's pointer conversion now occurs in its users.
CONN_WRAPPER = {
    "x86_64": (48, 56, 32,
               "4883ec38 4889d1 4889f2 488b8710050000 4889442420 488b8718050000 "
               "4889442428 48c744243090060000 488d742420", "4883c438 c3"),
    "arm64": (40, 48, 16, "a9bd7bfd 910003fd aa0203e3 aa0103e2 f9428804 f9428c05 "
              "a90117e4 d280d204 f90013e4 910043e1", "a8c37bfd d65f03c0"),
    "riscv64": (28, 32, 0, "1101 ec06 86b2 862e 51053283 e016 51853283 e416 "
                "69000293 e816 858a", "60e2 6105 8082"),
}


STREAM_WRAPPER = {
    "x86_64": (48, 56, 32,
               "4883ec38 4889d1 4889f2 488b8720050000 4889442420 488b8728050000 "
               "4889442428 48c744243070010000 488d742420", "4883c438 c3"),
    "arm64": (40, 48, 16, "a9bd7bfd 910003fd aa0203e3 aa0103e2 f9429004 f9429405 "
              "a90117e4 d2802e04 f90013e4 910043e1", "a8c37bfd d65f03c0"),
    "riscv64": (28, 32, 0, "1101 ec06 86b2 862e 52053283 e016 52853283 e416 "
                "17000293 e816 858a", "60e2 6105 8082"),
}
PEER_WRAPPER = {
    "x86_64": (60, 88, 32,
               "4883ec58 48897c2438 4889542440 4889f2 488b8730050000 4889442420 "
               "488b8738050000 4889442428 48c7442430b8000000 488d742420 488d4c2448",
               "488b442448 4885c0 7412 488b4c2438 4801c1 31d2 83790401 480f45c2 "
               "488b542440 488902 31c0 4883c458 c3"),
    "arm64": (44, 80, 16,
              "a9bb7bfd 910003fd a9028be0 aa0103e2 f9429804 f9429c05 "
              "a90117e4 d2801704 f90013e4 910043e1 9100e3e3",
              "f9401fe0 b40000c0 f94017e9 8b000129 b9400529 7100053f 9a9f0000 "
              "f9401be9 f9000120 aa1f03e0 a8c57bfd d65f03c0"),
    "riscv64": (32, 64, 0,
                "7139 fc06 ec2a f032 862e 53053283 e016 53853283 e416 0b800293 e816 858a 1034",
                "7522 c909 62e2 92aa 0042a283 4305 00628363 4501 7282 00a2b023 4501 70e2 6121 8082"),
}
PEND_WRAPPER = {
    "x86_64": (48, 56, 32,
               "4883ec38 4889d1 4889f2 488b8790050000 4889442420 488b8798050000 "
               "4889442428 48c744243060000000 488d742420", "4883c438 c3"),
    "arm64": (40, 48, 16, "a9bd7bfd 910003fd aa0203e3 aa0103e2 f942c804 f942cc05 "
              "a90117e4 d2800c04 f90013e4 910043e1", "a8c37bfd d65f03c0"),
    "riscv64": (28, 32, 0, "1101 ec06 86b2 862e 59053283 e016 59853283 e416 "
                "06000293 e816 858a", "60e2 6105 8082"),
}
POINTER_WRAPPERS = {"Conn": CONN_WRAPPER, "Stream": STREAM_WRAPPER, "Peer": PEER_WRAPPER, "Pend": PEND_WRAPPER}


def check_pointer_wrapper(owner, frame_data, address, positions, listing):
    offset, frame, descriptor, before, after = frame_data
    start, call = positions[address], positions[address + offset]
    if [row[1] for row in listing[start:call]] != before.split():
        raise ValueError(f"{owner} explicit Slot arguments or private descriptor differ")
    suffix = after.split()
    if [row[1] for row in listing[call + 1:call + 1 + len(suffix)]] != suffix:
        raise ValueError(f"{owner} status return or epilogue differs")
    return offset, {"caller": owner, "offset": offset, "frame": frame,
                    "descriptor_slot": descriptor, "passes_aligned_input_and_output": True}


def check_callers(runner, target, isa, leaf, nm, listing):
    offset, frame, slots, prologue, tables, args, select, peer, epilogue = FRAMES[isa]
    positions = {entry[0]: i for i, entry in enumerate(listing)}
    calls = {}
    for owner, table in zip(CALLERS, tables):
        address = linked_address(runner, target, 1, nm, owner)
        wrapper = owner.removeprefix("libp2p_").capitalize()
        if wrapper in POINTER_WRAPPERS and (ROOT / f"lean/Reference/{wrapper}.lean").is_file():
            frame_data = POINTER_WRAPPERS[wrapper][isa]
            moved, record = check_pointer_wrapper(owner, frame_data, address, positions, listing)
            calls[address + moved] = record
            continue
        start = positions[address]
        call = positions[address + offset]
        prefix = (prologue + " " + table + " " + args).split()
        suffix = (select + (" " + peer if owner == "libp2p_peer" else "") + " " + epilogue).split()
        if [row[1] for row in listing[start:call]] != prefix:
            raise ValueError(f"{runner}: {owner} descriptor or prologue differs")
        if [row[1] for row in listing[call + 1:call + 1 + len(suffix)]] != suffix:
            raise ValueError(f"{runner}: {owner} pointer conversion or epilogue differs")
        calls[address + offset] = {"caller": owner, "offset": offset, "frame": frame, "slots": slots}
    found = set()
    for address, _, op in listing:
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", op)
        if branch and int(branch[1], 16) == leaf:
            found.add(address)
    if found != calls.keys():
        raise ValueError(f"{runner}: Slot edges differ: {sorted(found)}")
    return list(calls.values())


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        branch = re.match(r"^(jae|jne|je) (0x[0-9a-f]+)(?: |$)", op)
        if branch:
            op = f"{branch[1]} +{int(branch[2], 16) - leaf}"
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 Slot decode differs: {decoded}")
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
        raise ValueError("expected three checked Slot instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: Slot image differs at {leaf:#x}")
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
