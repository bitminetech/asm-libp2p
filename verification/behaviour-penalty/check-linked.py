#!/usr/bin/env python3
"""Check the P7 counter leaf and every linked caller on each target."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[2]
linked = runpy.run_path(str(ROOT / "tests/verify/wake_at_linked_image.py"))
qevent = runpy.run_path(str(ROOT / "verification/qevent/check-linked.py"))
stream = runpy.run_path(str(ROOT / "verification/stream/check-linked.py"))
call_target = stream["RELOCATION"]["call_target"]
LEAF = "libp2p_behaviour_penalty"
CALLERS = ("libp2p_ctl_extensions", "libp2p_ctl_graft", "libp2p_heartbeat")
SITES = {
    "arm64": ((0x6C,), (0x178, 0x1a4), (0xAC,)),
    "x86_64": ((0x6E,), (0x1bb, 0x1ef), (0xCD,)),
    "riscv64": ((0x56,), (0x11c, 0x144), (0x8C,)),
}
JUMP = {"arm64": "b", "x86_64": "jmp", "riscv64": "j"}


def sext(value, width):
    sign = 1 << (width - 1)
    return (value ^ sign) - sign


def input_address(isa, setup):
    if isa == "x86_64":
        setup_add, lea = setup[-2:]
        pc, raw, _ = lea
        if setup_add[1] != "4881c780000000" or len(raw) != 14 or raw[:6] != "488d35":
            raise ValueError("counter pointer and count pointer setup differs")
        return pc + 7 + int.from_bytes(bytes.fromhex(raw[6:]), "little", signed=True)
    if isa == "arm64":
        setup_add, adr = setup[-2:]
        pc, raw, _ = adr
        opcode = int(raw, 16)
        if setup_add[1] != "91020000" or (opcode & 0x9F00001F) != 0x10000001:
            raise ValueError("counter pointer and count pointer setup differs")
        return pc + sext(((opcode >> 5) & 0x7FFFF) * 4 + ((opcode >> 29) & 3), 21)
    setup_add, auipc, addi = setup[-3:]
    pc, upper, _ = auipc
    upper = int(upper, 16)
    low = int(addi[1], 16)
    if setup_add[1] != "08050513" or (upper & 0xFFF) != 0x597 or (low & 0xFFFFF) != 0x58593:
        raise ValueError("counter pointer and count pointer setup differs")
    return pc + sext(upper & 0xFFFFF000, 32) + sext(low >> 20, 12)


def raw_bytes(isa, raw):
    code = bytes.fromhex(raw)
    return code if isa == "x86_64" else code[::-1]


def jump_target(isa, address, raw):
    code = raw_bytes(isa, raw)
    if isa == "x86_64" and len(code) == 2 and code[0] == 0xEB:
        return address + 2 + sext(code[1], 8)
    if isa == "x86_64" and len(code) == 5 and code[0] == 0xE9:
        return address + 5 + int.from_bytes(code[1:], "little", signed=True)
    word = int.from_bytes(code, "little")
    if isa == "arm64" and len(code) == 4 and word >> 26 == 5:
        return address + 4 * sext(word & 0x3FFFFFF, 26)
    if isa == "riscv64" and len(code) == 4 and (word & 0xFFF) == 0x6F:
        return call_target(isa, address, (word | 0x80).to_bytes(4, "little"))
    if isa == "riscv64" and len(code) == 2 and (word & 0xE003) == 0xA001:
        offset = sum(((word >> bit) & 1) << i for i, bit in
                     enumerate((0, 3, 4, 5, 11, 2, 7, 6, 9, 10, 8, 12)) if i)
        return address + sext(offset, 12)
    raise ValueError(f"unexpected direct-vector jump encoding {raw}")


def mac_vector_symbol(runner, name):
    link_name = "_test_behaviour_penalty" if name == "test_behaviour_penalty" else name
    mapping = runner.with_suffix(".map").read_text()
    objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", mapping, re.M))
    entries = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+" +
                         re.escape(link_name) + r"$", mapping, re.M)
    if len(entries) != 1 or Path(objects.get(entries[0][1], "")).name != "behaviour-penalty-test.o":
        raise ValueError(f"{runner}: linked definition of {name} is missing")
    return int(entries[0][0], 16)


def run(args):
    os, isa = args.target.split("-", 1)
    image = bytes(json.loads(args.model.read_text())[isa])
    text_bytes = linked["text_bytes"]
    address = lambda name, size: linked["linked_address"](args.runner, args.target, size, args.nm, name)
    leaf = address(LEAF, len(image))
    if text_bytes(args.runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{args.runner}: leaf image differs")
    listing = linked["disassembly"](args.runner, args.objdump, isa)
    expected = {address(name, 1) + offset for name, offsets in zip(CALLERS, SITES[isa]) for offset in offsets}
    delivery = None
    if isa == "riscv64":
        delivery = address("libp2p_score_delivery", 1) + 164
        expected.add(delivery)
    found = set()
    inputs = set()
    for index, (pc, raw, op) in enumerate(listing):
        # LUI embeds a 20-bit constant. It can numerically overlap the leaf
        # after linking, so confirm the non-branch opcode before skipping it.
        if isa == "riscv64" and op.startswith("lui ") and len(raw) == 8 and int(raw, 16) & 0x7F == 0x37:
            continue
        edge = qevent["LOCAL"].match(op)
        if edge is None or not leaf <= int(edge[2], 16) < leaf + len(image) or leaf <= pc < leaf + len(image):
            continue
        if edge[1] not in qevent["CALLS"] or int(edge[2], 16) != leaf:
            raise ValueError(f"unexpected transfer into the leaf at {pc:#x}")
        if pc not in expected or call_target(isa, pc, raw_bytes(isa, raw)) != leaf:
            raise ValueError(f"unexpected caller edge at {pc:#x}")
        found.add(pc)
        if pc == delivery:
            # The capped delivery update passes a private aligned count of one.
            setup = "0085b603 39853683 02068663 54053683 1c800713 02e60733 00d706b3 00d506b3 0006b703 00070863 0086b703 00277713 00071663 00000513 00008067 00068813 0005b683 54853703 02e686b3 00c68633 55053683 04000713 02e60733 00d706b3 00d50533 0105b603 00053683 0026f693 fc010113 00113023 00a13423 01013823 00d13c23 00100713 02e13823 08060263 01850513 17083683 02a13023 02d13423 03010593".split()
            if [row[1] for row in listing[index-len(setup):index]] != setup or listing[index+1][1] != "02013503":
                raise ValueError(f"{args.runner}: delivery counter setup or continuation changed")
        else:
            inputs.add(input_address(isa, listing[index - 3:index]))
    if found != expected or len(inputs) != 1:
        raise ValueError(f"{args.runner}: moved or missing P7 callers")
    constant, = inputs
    if constant % 8 or text_bytes(args.runner, constant, 8, args.objdump) != (1).to_bytes(8, "little"):
        raise ValueError(f"{args.runner}: caller count is not the aligned literal one")
    symbol = (lambda name: mac_vector_symbol(args.vectors_runner, name)) if os == "macos" else (
        lambda name: qevent["vector_address"](args.vectors_runner, os, args.nm, name))
    entry, direct = symbol("test_behaviour_penalty"), symbol(LEAF)
    if text_bytes(args.vectors_runner, direct, len(image), args.objdump) != image:
        raise ValueError(f"{args.vectors_runner}: vector leaf image differs")
    instructions = linked["disassembly"](args.vectors_runner, args.objdump, isa,
                                          f"--start-address={entry:#x}", f"--stop-address={entry + 5:#x}")
    pc, raw, op = instructions[0]
    if pc != entry or op.split()[0].removesuffix("q") != JUMP[isa] or jump_target(isa, pc, raw) != direct:
        raise ValueError(f"{args.vectors_runner}: direct trampoline does not reach the leaf")
    print(json.dumps({"target": args.target, "callers": sorted(found), "input_constant": constant,
                      "runner_sha256": sha256(args.runner.read_bytes()).hexdigest(),
                      "vectors_sha256": sha256(args.vectors_runner.read_bytes()).hexdigest()}, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=linked["TARGETS"])
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    run(parser.parse_args())
