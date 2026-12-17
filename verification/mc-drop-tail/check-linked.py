#!/usr/bin/env python3
"""Check the message-cache eviction function and both calling adapters."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

shared = runpy.run_path(str(Path(__file__).resolve().parents[2] / "tests/verify/wake_at_linked_image.py"))
ROOT, TARGETS = shared["ROOT"], shared["TARGETS"]
linked_address = shared["linked_address"]
text_bytes = shared["text_bytes"]
disassembly = shared["disassembly"]
call_target = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))["call_target"]
ENTRY = "libp2p_mc_drop_tail"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 23, "x86_64": 21, "riscv64": 26}
CALLERS = {
    "arm64": (
        ("libp2p_mc_put",
         "a9be7bfd 910003fd f9000be0 f9000fe1 f9430804 f942bc05 eb05009f 54000063 91008021 libp2p_mc_drop_tail f9400be0 f9400fe1 f9400024 8b040000 91002021 libp2p_idx_add f9400be0 f9400fe1 f9400c23 f9402024 8b040004 f9402425 f9000085 f9402825 f9000485 f9402c25 f9000885 f9403025 f9000c85 f9403425 f9001085 f9403825 f9001485 f9403c25 f9001885 f9404025 f9001c85 f9404425 f9002085 d2800025 f9002485 f9401c25 8b050085 91014084 f900009f 91002084 eb05009f 54ffffa1 f942bc04 91000463 eb04007f 54000043 d2800003 f9030403 f9430804 91000484 f9030804 d2800000 a8c27bfd d65f03c0"),
        ("libp2p_mc_shift",
         "a9bc7bfd 910003fd f9000be0 f9400be0 f9430804 b4000364 f9430405 f942bc06 cb0400a5 937ffca7 8a0600e7 8b0700a5 f942c403 f942b802 9b0308a2 8b020004 f9402087 f9419401 8b0100e7 f9431001 eb0100ff 54000168 f9401887 8b0600c6 f9000fe7 f90013e6 f90017e5 f9001be3 f9001fe2 910063e1 libp2p_mc_drop_tail 17ffffe4 d2800000 a8c47bfd d65f03c0"),
    ),
    "x86_64": (
        ("libp2p_mc_put",
         "4883ec18 48893c24 4889742408 488b8710060000 483b8778050000 7209 4883c620 libp2p_mc_drop_tail 488b3c24 488b742408 48033e 4883c608 libp2p_idx_add 488b3c24 488b742408 488b4e18 4c8b4640 4901f8 488b4648 498900 488b4650 49894008 488b4658 49894010 488b4660 49894018 488b4668 49894020 488b4670 49894028 488b4678 49894030 488b8680000000 49894038 488b8688000000 49894040 b801000000 49894048 4c8b4e38 4d01c1 4983c050 31c0 498900 4983c008 4d39c8 75f4 4883c101 483b8f78050000 7202 31c9 48898f08060000 488b8710060000 4883c001 48898710060000 31c0 4883c418 c3 0f1f00"),
        ("libp2p_mc_shift",
         "4883ec38 48893c24 488b3c24 488b8710060000 4885c0 747a 4c8b8708060000 4c8b8f78050000 4929c0 4c89c0 48c1f83f 4c21c8 4901c0 488b8f88050000 4c89c2 480fafd1 48039770050000 488d3417 488b4640 48038728030000 483b8720060000 772f 488b4630 4d01c9 4889442408 4c894c2410 4c89442418 48894c2420 4889542428 488d742408 libp2p_mc_drop_tail e976ffffff 31c0 4883c438 c3"),
    ),
    "riscv64": (
        ("libp2p_mc_put",
         "fe010113 00113023 00a13423 00b13823 61053703 57853783 00f76663 02058593 libp2p_mc_drop_tail 00813503 01013583 0005b703 00e50533 00858593 libp2p_idx_add 00813503 01013583 0185b683 0405b703 00e50733 0485b783 00f73023 0505b783 00f73423 0585b783 00f73823 0605b783 00f73c23 0685b783 02f73023 0705b783 02f73423 0785b783 02f73823 0805b783 02f73c23 0885b783 04f73023 00100793 04f73423 0385b783 00f707b3 05070713 00073023 00870713 fef71ce3 57853703 00168693 00e6e463 00000693 60d53423 61053703 00170713 60e53823 00000513 00013083 02010113 00008067 00000013 00000013"),
        ("libp2p_mc_shift",
         "fc010113 00113023 00a13423 00813503 61053703 06070663 60853783 57853803 40e787b3 43f7d893 0108f8b3 011787b3 58853683 57053603 02d78733 00e60633 00c50733 04073883 32853583 00b888b3 62053583 0315e663 03073883 01080833 01113c23 03013023 02f13423 02d13823 02c13c23 01810593 libp2p_mc_drop_tail f91ff06f 00000513 00013083 04010113 00008067"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    locations = {addr: j for j, (addr, _, _) in enumerate(listing)}
    expected = set()
    evidence = []
    for name, pattern in CALLERS[isa]:
        start = linked_address(runner, target, 1, nm, name)
        first = locations[start]
        cursor = start
        for j, pin in enumerate(pattern.split()):
            addr, raw, decoded = listing[first+j]
            if addr != cursor:
                raise ValueError(f"{runner}: instruction gap in {name}")
            enc = bytes.fromhex(raw)
            cursor += len(enc)
            if not pin.startswith("libp2p_"):
                if raw != pin:
                    raise ValueError(f"{runner}: changed adapter in {name}+{addr-start}")
                continue
            dest = linked_address(runner, target, 1, nm, pin)
            branch = BRANCH.match(decoded)
            if not branch or branch[1] not in CALL_OPS or int(branch[2], 16) != dest or call_target(
                    isa, addr, enc if isa == "x86_64" else enc[::-1]) != dest:
                raise ValueError(f"{runner}: mismatched call to {pin} in {name}")
            if pin == ENTRY:
                expected.add(addr)
                evidence.append(dict(caller=name, offset=addr-start, resume=cursor-start))
    if len(expected) != 2:
        raise ValueError(f"{runner}: overlapping entry adapters")
    for addr, _, op in listing:
        branch = BRANCH.match(op)
        if branch and not leaf <= addr < leaf+length and leaf <= int(branch[2], 16) < leaf+length:
            if addr not in expected:
                raise ValueError(f"{runner}: unexpected incoming branch at {addr:#x}")
            expected.remove(addr)
    if expected:
        raise ValueError(f"{runner}: missing mc-drop-tail call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mc-drop-tail-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


def check_vector_entry(runner, system, isa, model, nm, objdump):
    leaf = vector_address(runner, system, nm, ENTRY)
    entry = vector_address(runner, system, nm, "_test_mc_drop_tail" if system == "macos" else "test_mc_drop_tail")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--model", type=Path, required=True)
    parser.add_argument("--vectors-runner", type=Path, required=True)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    system, isa = args.target.split("-", 1)
    runner = args.runner or ROOT / "build" / args.target / ("runner.exe" if system == "windows" else "runner")
    images = json.loads(args.model.read_text())
    if set(images) != set(LENGTHS):
        raise ValueError("expected a mc-drop-tail image for each ISA")
    image = bytes(images[isa]["entry"])
    offsets = {"arm64": (49296, 1776), "x86_64": (50816, 1744), "riscv64": (37136, 1392)}
    if len(image) != {"arm64": 92, "x86_64": 102, "riscv64": 104}[isa]:
        raise ValueError("incorrect mc-drop-tail extent")
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    test_leaf = vector_address(args.vectors_runner, system, args.nm, ENTRY)
    callees = {}
    for name, distance in zip(("heap_free", "idx_del"), offsets[isa]):
        symbol = "libp2p_" + name
        body = bytes(images[isa][name])
        base = linked_address(runner, args.target, len(body), args.nm, symbol)
        test = vector_address(args.vectors_runner, system, args.nm, symbol)
        if not body or leaf - base != distance or test_leaf - test != distance:
            raise ValueError(f"{runner}: wrong relative address for {symbol}")
        for path, address in ((runner, base), (args.vectors_runner, test)):
            if text_bytes(path, address, len(body), args.objdump) != body:
                raise ValueError(f"{path}: wrong callee image for {symbol}")
        callees[symbol] = {"address": base, "image_sha256": hashlib.sha256(body).hexdigest()}
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf, "callees": callees,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
