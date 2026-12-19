#!/usr/bin/env python3
"""Compare linked topic cleanup instructions and original caller setup and continuations with the reviewed images."""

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
LEAF = "libp2p_topic_tidy"
X86 = (
    (0, 4, "mov rax, qword ptr [rdi + 0x8]"),
    (4, 7, "or rax, qword ptr [rdi + 0x138]"),
    (11, 7, "or rax, qword ptr [rdi + 0x120]"),
    (18, 7, "or rax, qword ptr [rdi + 0x128]"),
    (25, 2, "jne +34"),
    (27, 7, "mov qword ptr [rdi], 0x0"),
    (34, 2, "xor eax, eax"),
    (36, 1, "ret"),
)

# Original frame allocation, call offset, topic argument, and continuation.
CALLERS = {'arm64': {'libp2p_gossip_peer_down': ('a9b67bfd', 280, 'aa1703e0', '910006b5 17ffffce a94573fb'),
           'libp2p_rpc_sub': ('a9b77bfd', 936, 'aa1903e0', '910983ff a94573fb a9446bf9'),
           'libp2p_on_unsubscribe': ('a9a57bfd', 416, 'aa1303e0', 'a94573fb a9446bf9 a94363f7'),
           'libp2p_fanout_maintain': ('a9b67bfd', 120, 'aa1303e0', "14000074 d2800015 f9429f69")},
 'riscv64': {'libp2p_gossip_peer_down': ('7171', 198, '8556', '0985 bf9d 6082'),
             'libp2p_rpc_sub': ('d4010113', 728, '855e', '6082 6422 64c2'),
             'libp2p_on_unsubscribe': ('7121', 316, '8526', '6082 6422 64c2'),
             'libp2p_fanout_maintain': ('7171', 84, '8526', "a281 4981 538cb283")},
 'x86_64': {'libp2p_gossip_peer_down': ('4883ec68', 289, '4889d7', '49ffc4 e91cffffff 4883c468'),
            'libp2p_rpc_sub': ('4881ec78020000', 1087, '488b7c2410', '4881c478020000 415f 415e'),
            'libp2p_on_unsubscribe': ('4881ec78010000', 455, '4889df', '4881c478010000 415f 415e'),
            'libp2p_fanout_maintain': ('4883ec68', 107, '4889df', "e90b020000 4531e4 4d3ba738050000")}}


FANOUT_CLEAR_ALLOCATIONS = {
    "x86_64": (4, "4883ec18"), "arm64": (0, "a9bb7bfd"), "riscv64": (0, "7139"),
}
FANOUT_MAINTAIN = {
    "arm64": (120, "aa1403e0"), "x86_64": (112, "4889ef"), "riscv64": (90, "854a"),
}


def check_callers(runner, target, isa, leaf, nm, listing):
    expected = {}
    positions = {address: index for index, (address, _, _) in enumerate(listing)}
    fanout = linked_address(runner, target, 1, nm, "libp2p_fanout_clear_topic")
    alloc_index, opcode = FANOUT_CLEAR_ALLOCATIONS[isa]
    migrated = listing[positions[fanout] + alloc_index][1] == opcode
    for owner, (allocation, offset, prefix, suffix) in CALLERS[isa].items():
        if migrated and owner == "libp2p_fanout_maintain":
            offset, prefix = FANOUT_MAINTAIN[isa]
        base = linked_address(runner, target, 1, nm, owner)
        alloc_index = positions[base] + (6 if isa == "x86_64" else 0)
        if listing[alloc_index][1] != allocation:
            raise ValueError(f"{runner}: {owner} changed stack allocation")
        expected[base + offset] = (owner, offset, prefix.split(), suffix.split())

    calls = []
    for index, (address, _, operation) in enumerate(listing):
        branch = re.match(r"^(?:callq?|bl|jal) (?:ra, )?(0x[0-9a-f]+)(?: |$)", operation)
        if not branch or int(branch[1], 16) != leaf:
            continue
        if address not in expected:
            raise ValueError(f"{runner}: unexpected topic cleanup call at {address:#x}")
        owner, offset, prefix, suffix = expected.pop(address)
        before = [row[1] for row in listing[index - len(prefix):index]]
        after = [row[1] for row in listing[index + 1:index + 1 + len(suffix)]]
        if before != prefix or after != suffix:
            raise ValueError(f"{runner}: {owner}+{offset} changed argument or result bytes")
        calls.append({"caller": owner, "offset": offset,
                      "setup": before, "continuation": after})
    if expected:
        raise ValueError(f"{runner}: missing topic cleanup call edges {sorted(expected)}")
    return calls


def check_x86(listing, leaf, size):
    decoded = []
    for address, raw, op in listing:
        if not leaf <= address < leaf + size:
            continue
        branch = re.match(r"^(jne|je) (0x[0-9a-f]+)(?: |$)", op)
        if branch:
            op = f"{branch[1]} +{int(branch[2], 16) - leaf}"
        decoded.append((address - leaf, len(raw) // 2, op))
    if tuple(decoded) != X86:
        raise ValueError(f"x86 topic cleanup decode differs: {decoded}")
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
        raise ValueError("expected three checked topic cleanup instruction images")
    expected = bytes(model[isa])
    leaf = linked_address(runner, options.target, len(expected), options.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), options.objdump)
    if expected != actual:
        raise ValueError(f"{runner}: topic cleanup image differs at {leaf:#x}")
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
