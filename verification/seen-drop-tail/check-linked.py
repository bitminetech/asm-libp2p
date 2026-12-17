#!/usr/bin/env python3
"""Check the seen-ring eviction leaf and both calling adapters."""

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
ENTRY = "libp2p_seen_drop_tail"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 71, "x86_64": 70, "riscv64": 77}
CALLERS = {
    "arm64": (
        ("libp2p_seen_add",
         "a9bd7bfd 910003fd f9000be0 f9000fe1 f90013e2 f9430004 f942b005 eb05009f 54000103 91180003 f942ac02 8b020002 f9400024 8b040000 91008021 libp2p_seen_drop_tail f9400be0 f9400fe1 f9400024 8b040000 91002021 libp2p_idx_add f9400be0 f9400fe1 f94013e2 f9400c23 f9000043 f942ac04 d2800c05 9b051064 8b040004 f9401c25 f9000085 f9402025 f9000485 f9402425 f9000885 f9402825 f9000c85 f9402c25 f9001085 f9403025 f9001485 f9403425 f9001885 f9403825 f9002085 f9001c9f f900249f f900289f f9002c9f f942b004 91000463 eb04007f 54000043 d2800003 f902fc03 f9430004 91000484 f9030004 d2800000 a8c37bfd d65f03c0"),
        ("libp2p_seen_expire",
         "a9bd7bfd 910003fd f9000be0 f9000fe1 f90013e2 f90017e3 f9400be0 f9400fe1 f94013e2 f94017e3 f9400064 b4000244 f9400c25 f9401026 cb0400a5 937ffca7 8a0600e7 8b0700a5 d2800c06 9b0608a6 f94014c6 f9401827 8b0700c6 f9401427 eb0700df 54000088 f9000425 libp2p_seen_drop_tail 17ffffea d2800000 a8c37bfd d65f03c0"),
    ),
    "x86_64": (
        ("libp2p_seen_add",
         "4883ec28 48893c24 4889742408 4889542410 488b8700060000 483b8760050000 721d 488d8f00060000 488b9758050000 4801fa 48033e 4883c620 libp2p_seen_drop_tail 488b3c24 488b742408 48033e 4883c608 libp2p_idx_add 488b3c24 488b742408 488b542410 488b4e18 48890a 4c6bc160 4c038758050000 4901f8 488b4638 498900 488b4640 49894008 488b4648 49894010 488b4650 49894018 488b4658 49894020 488b4660 49894028 488b4668 49894030 488b4670 49894040 31c0 49894038 49894048 49894050 49894058 4883c101 483b8f60050000 7202 31c9 48898ff8050000 488b8700060000 4883c001 48898700060000 31c0 4883c428 c3"),
        ("libp2p_seen_expire",
         "4883ec28 48893c24 4889742408 4889542410 48894c2418 488b3c24 488b742408 488b542410 488b4c2418 488b01 4885c0 743e 4c8b4618 4c8b4e20 4929c0 4c89c0 48c1f83f 4c21c8 4901c0 496bc060 4801d0 488b4028 4c8b4e30 4c01c8 4c8b4e28 4c39c8 770b 4c894608 libp2p_seen_drop_tail eba7 31c0 4883c428 c3"),
    ),
    "riscv64": (
        ("libp2p_seen_add",
         "fd010113 00113023 00a13423 00b13823 00c13c23 60053703 56053783 02f76063 60050693 55853603 00c50633 0005b703 00e50533 02058593 libp2p_seen_drop_tail 00813503 01013583 0005b703 00e50533 00858593 libp2p_idx_add 00813503 01013583 01813603 0185b683 00d63023 55853703 06000793 02f687b3 00e78733 00e50733 0385b783 00f73023 0405b783 00f73423 0485b783 00f73823 0505b783 00f73c23 0585b783 02f73023 0605b783 02f73423 0685b783 02f73823 0705b783 04f73023 02073c23 04073423 04073823 04073c23 56053703 00168693 00e6e463 00000693 5ed53c23 60053703 00170713 60e53023 00000513 00013083 03010113 00008067"),
        ("libp2p_seen_expire",
         "fd010113 00113023 00a13423 00b13823 00c13c23 02d13023 00813503 01013583 01813603 02013683 0006b703 04070463 0185b783 0205b803 40e787b3 43f7d893 0108f8b3 011787b3 06000813 03078833 00c80833 02883803 0305b883 01180833 0285b883 0108e863 00f5b423 libp2p_seen_drop_tail fa9ff06f 00000513 00013083 03010113 00008067"),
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
        raise ValueError(f"{runner}: missing seen-drop-tail call")
    return evidence


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "seen-drop-tail-test.o":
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
    entry = vector_address(runner, system, nm, "_test_seen_drop_tail" if system == "macos" else "test_seen_drop_tail")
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
        raise ValueError("expected a seen-drop-tail image for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    body = image[15 if isa == "x86_64" else 24:]
    inner = linked_address(runner, args.target, len(body), args.nm, "libp2p_idx_del")
    if text_bytes(runner, inner, len(body), args.objdump) != body:
        raise ValueError(f"{runner}: inlined deletion differs from the standalone function")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
