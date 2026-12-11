#!/usr/bin/env python3
"""Bind the wake deadline statements to the linked leaf and its direct caller argument setup."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

shared = runpy.run_path(str(Path(__file__).with_name("varint_put_linked_image.py")))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address, text_bytes = shared["linked_address"], shared["text_bytes"]
LEAF = "libp2p_wake_at"

X86_INSTRUCTIONS = (
    (0, 3, "mov rcx, qword ptr [rsi]"),
    (3, 3, "cmp rcx, qword ptr [rdi]"),
    (6, 2, "jae +11"),
    (8, 3, "mov qword ptr [rdi], rcx"),
    (11, 2, "xor eax, eax"),
    (13, 1, "ret"),
)

# Displacements are the little-endian byte slots whose extents are independently
# audited in the caller frames. Encodings are in llvm-objdump's display order.
SETUP = {
    "x86_64": {
        "output": "498d7e18",
        "now": ("498d7610",),
        "heartbeat": ("498db718060000",),
        "decay": ("498db728060000",),
        "computed": ("48897c2420", "488d742420"),
    },
    "arm64": {
        "output": "91006380",
        "now": ("91004381",),
        "heartbeat": ("91186361",),
        "decay": ("9118a361",),
        "computed": ("f90033e0", "910183e1"),
    },
    "riscv64": {
        "output": "018d0513",
        "now": ("010d0593",),
        "heartbeat": ("618c8593",),
        "decay": ("628c8593",),
        "computed": ("f8aa", "188c"),
    },
}

# Each offset is measured from the named callable symbol in the linked core.
# The caller-owned candidate time lies beyond these saved slots and
# within the enlarged frame allocated by the linked prologue.
COMPUTED_FRAMES = {
    "x86_64": ("53", "55", "4154", "4155", "4156", "4157", "4883ec38"),
    "arm64": ("a9b97bfd", "910003fd", "a90153f3", "a9025bf5", "a90363f7", "a9046bf9", "a90573fb"),
    "riscv64": ("7119", "e006", "e422", "e826", "ec4a", "f04e", "f452", "f856",
                "fc5a", "e0de", "e4e2", "e8e6", "ecea", "f0ee"),
}

GOSSIP_TIMER_ALLOCATION = {"x86_64": "4883ec48", "arm64": "a9b87bfd", "riscv64": "7175"}

CALLERS = {
    "libp2p_step": ("now",),
    "libp2p_timers": ("computed",),
    "libp2p_drain": ("now",),
    "libp2p_gossip_timers": ("computed", "computed", "computed", "heartbeat", "decay"),
    "libp2p_quic_actions": ("now",),
    "libp2p_quic_pump": ("now", "now", "computed"),
}
CALL_OFFSETS = {
    "x86_64": ((380,), (113,), (154,), (132, 156, 237, 314, 389), (141,), (185, 205, 252)),
    "arm64": ((408,), (132,), (168,), (140, 164, 244, 312, 376), (152,), (276, 296, 332)),
    "riscv64": ((298,), (106,), (144,), (114, 130, 188, 242, 296), (122,), (178, 198, 228)),
}


def disassembly(runner, objdump, isa, *args):
    command = [objdump, "-d"]
    if isa == "x86_64":
        command.append("--x86-asm-syntax=intel")
    listing = subprocess.check_output([*command, *args, str(runner)], text=True)
    return [(int(pc, 16), "".join(raw.split()), " ".join(operation.split()))
            for pc, raw, operation in re.findall(
                r"^[ \t]*([0-9a-f]+):[ \t]+([0-9a-f ]+)\t([a-z][^\n]*)$",
                listing, re.MULTILINE)]


def direct_calls(runner, objdump, isa, leaf, owners):
    listing = disassembly(runner, objdump, isa)
    positions = {entry[0]: index for index, entry in enumerate(listing)}
    for owner, sources in CALLERS.items():
        if "computed" in sources:
            frame = COMPUTED_FRAMES[isa]
            if owner == "libp2p_gossip_timers":
                position = len(frame) - 1 if isa == "x86_64" else 0
                frame = (*frame[:position], GOSSIP_TIMER_ALLOCATION[isa], *frame[position + 1:])
            start = positions[owners[owner]]
            if tuple(entry[1] for entry in listing[start:start + len(frame)]) != frame:
                raise ValueError(f"{runner}: wrong linked stack allocation for {owner}")
    setup = SETUP[isa]
    expected = {
        owners[owner] + offset: (owner, source, offset)
        for (owner, sources), offsets in zip(CALLERS.items(), CALL_OFFSETS[isa])
        for source, offset in zip(sources, offsets)
    }
    calls = []
    for index, (address, _, op) in enumerate(listing):
        call = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", op)
        if not call or int(call[1], 16) != leaf:
            continue
        preceding = [entry[1] for entry in listing[max(0, index - 3):index]]
        if preceding[-1:] != [setup["output"]]:
            raise ValueError(f"{runner}: unexpected output pointer at {address:#x}")
        source = next((source for source, sequence in setup.items() if source != "output"
                       and preceding[-1 - len(sequence):-1] == list(sequence)), None)
        if source is None:
            raise ValueError(f"{runner}: unexpected input pointer at {address:#x}")
        reviewed = expected.pop(address, None)
        if reviewed is None or reviewed[1] != source:
            raise ValueError(f"{runner}: unreviewed call or input at {address:#x}")
        owner, _, offset = reviewed
        calls.append({"caller": owner, "input": source, "offset": offset})
    if expected:
        raise ValueError(f"{runner}: missing linked calls: {expected}")
    return calls


def check_x86(runner, objdump, leaf, size):
    listing = disassembly(runner, objdump, "x86_64", f"--start-address={leaf:#x}",
                          f"--stop-address={leaf + size:#x}")
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        branch = re.match(r"^jae (0x[0-9a-f]+)(?: |$)", op)
        if branch:
            op = f"jae +{int(branch[1], 16) - leaf}"
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86_INSTRUCTIONS:
        raise ValueError(f"{runner}: x86 instruction decode differs: {decoded}")
    return len(decoded)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    os_name, isa = args.target.split("-", 1)
    runner = args.runner or ROOT / "build" / args.target / ("runner.exe" if os_name == "windows" else "runner")
    model = json.loads(args.model.read_text())
    if set(model) != {"arm64", "x86_64", "riscv64"}:
        raise ValueError("expected all three independently exported instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, args.target, len(expected), args.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), args.objdump)
    if actual != expected:
        raise ValueError(f"{args.target}: linked bytes differ at {leaf:#x}")
    owners = {
        owner: linked_address(runner, args.target, 1, args.nm,
                              "_" + owner if os_name == "macos" and owner == "libp2p_step" else owner)
        for owner in CALLERS
    }
    result = {
        "target": args.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "calls": direct_calls(runner, args.objdump, isa, leaf, owners),
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86(runner, args.objdump, leaf, len(expected))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
