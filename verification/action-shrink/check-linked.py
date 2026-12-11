#!/usr/bin/env python3
"""Bind the proved action-list image and the borrow at its production call."""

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
FRAMES = {
    "x86_64": ("53", "55", "4154", "4155", "4156", "4157", "4881ecd8000000"),
    "arm64": ("a9af7bfd", "910003fd", "a90153f3", "a9025bf5", "a90363f7", "a9046bf9", "a90573fb"),
    "riscv64": ("712d", "e006", "e422", "e826", "ec4a", "f04e", "f452", "f856",
                "fc5a", "e0de", "e4e2", "e8e6", "ecea", "f0ee"),
}
ENTRY = "libp2p_action_shrink"
CALLER = "libp2p_drain_conn"
ALLOCATE = {
    "x86_64": (0xb6, "488b3424 4883c627 4883e6f8 bf04000000", "4889c5 4885ed"),
    "arm64": (0xb4, "91009ee1 927df021 d2800080", "aa0003f4 d2800040"),
    "riscv64": (0x8c, "027a8593 99e1 4511", "892a 4509"),
}
APPEND_LAYOUT = {
    "x86_64": (0x14, "4d8b6608 498b442410 498b0c24 4883e918 4829c1 4839e9 7240 "
               "4d8d6c0418 4801e8 4989442410"),
    "arm64": (0x24, "f9400795 f9400aa9 f94002aa d100614a cb09014a d2800000 eb14015f 54000203 "
              "910062b6 8b0902d6 8b140129 f9000aa9"),
    "riscv64": (0x20, "008d3983 0109b283 0009b303 1321 40530333 4501 03236663 "
                "01898a13 9a16 92ca 0059b823"),
}
CALLS = {
    "arm64": (272, 96, {
        0x3d8: ("partial", "91009ec9 927df129 f90033e9 910183e0 aa1403e1 f9400782 91004042",
                "f9404a69 8b160129 f9004a69 d2800020"),
        0x404: ("drop", "f90033ff 910183e0 aa1403e1 f9400782 91004042", "d2800000"),
    }),
    "x86_64": (216, 40, {
        0x437: ("partial", "498d4527 4883e0f8 4889442428 488d7c2428 4889ee 498b5608 4883c210",
                "4c01ab90000000 b801000000"),
        0x463: ("drop", "48c744242800000000 488d7c2428 4889ee 498b5608 4883c210", "31c0"),
    }),
    "riscv64": (288, 112, {
        0x276: ("partial", "027a0293 ff82f293 f896 1888 85ca 008d3603 0641",
                "0904b283 92d2 0854b823 4505"),
        0x294: ("drop", "f882 1888 85ca 008d3603 0641", "4501"),
    }),
}
X86 = (
    "mov r8, qword ptr [rdi]", "mov rax, qword ptr [rsi]", "mov rcx, qword ptr [rdx]",
    "sub rax, r8", "sub rcx, rax", "mov qword ptr [rsi], r8", "mov qword ptr [rdx], rcx",
    "xor eax, eax", "ret",
)
BRANCH = re.compile(r"^(callq?|bl|jal|j|jmpq?|b) (?:ra, )?(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}


def check_setup(listing, index, before, after):
    before, after = before.split(), after.split()
    return ([row[1] for row in listing[index - len(before):index]] == before and
            [row[1] for row in listing[index + 1:index + 1 + len(after)]] == after)


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    frame, slot, specs = CALLS[isa]
    caller = linked_address(runner, target, 1, nm, CALLER)
    append = linked_address(runner, target, 1, nm, "libp2p_action")
    sites = {address: index for index, (address, _, _) in enumerate(listing)}
    append_layout, append_bytes = APPEND_LAYOUT[isa]
    append_words = append_bytes.split()
    append_at = sites[append + append_layout]
    if [row[1] for row in listing[append_at:append_at + len(append_words)]] != append_words:
        raise ValueError(f"{runner}: the allocator's capacity and append accounting differs")
    start = sites[caller]
    prologue = FRAMES[isa]
    if tuple(row[1] for row in listing[start:start + len(prologue)]) != prologue or slot % 8 or slot + 8 > frame:
        raise ValueError(f"{runner}: {CALLER} does not reserve the registered request word")
    allocate, before, after = ALLOCATE[isa]
    index = sites[caller + allocate]
    branch = BRANCH.match(listing[index][2])
    if not (branch and branch[1] in CALL_OPS and int(branch[2], 16) == append and
            check_setup(listing, index, before, after)):
        raise ValueError(f"{runner}: expected the real last-action allocation")
    offsets, edges = set(), []
    for index, (address, _, operation) in enumerate(listing):
        branch = BRANCH.match(operation)
        if not branch or not leaf <= int(branch[2], 16) < leaf + length:
            continue
        offset = address - caller
        if int(branch[2], 16) != leaf or branch[1] not in CALL_OPS or offset not in specs:
            raise ValueError(f"{runner}: unexpected branch into {ENTRY} at {address:#x}")
        name, setup, result = specs[offset]
        if not check_setup(listing, index, setup, result):
            raise ValueError(f"{runner}: changed {CALLER} {name} arguments or continuation")
        offsets.add(offset)
        edges.append({"caller": CALLER, "path": name, "offset": offset, "frame": frame,
                      "request_slot": slot, "count_offset": 16, "allocation_offset": allocate,
                      "append_layout_offset": append_layout,
                      "setup": setup.split(), "continuation": result.split()})
    if offsets != set(specs):
        raise ValueError(f"{runner}: expected both original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "action-shrink-test.o":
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
    entry = vector_address(runner, system, nm, "_test_action_shrink" if system == "macos" else "test_action_shrink")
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
    if set(images) != set(CALLS):
        raise ValueError("expected three independently pinned images")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if len(decoded) != 9 or (isa == "x86_64" and decoded != X86):
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
