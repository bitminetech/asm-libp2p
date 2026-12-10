#!/usr/bin/env python3
"""Compare the reviewed protobuf size model and direct calls in a linked runner."""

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
check_x86_disassembly = shared["check_x86_disassembly"]
LEAF = "libp2p_pb_size"
ADAPTER = "libp2p_pb_size_values"

X86_INSTRUCTIONS = (
    (0, 3, "mov r8, qword ptr [rdi]"),
    (3, 3, "mov r9, qword ptr [rsi]"),
    (6, 4, "shl r8, 0x3"),
    (10, 4, "or r8, 0x2"),
    (14, 3, "mov r10, r9"),
    (17, 5, "mov ecx, 0x2"),
    (22, 7, "cmp r8, 0x80"),
    (29, 2, "jb +40"),
    (31, 4, "shr r8, 0x7"),
    (35, 3, "inc rcx"),
    (38, 2, "jmp +22"),
    (40, 7, "cmp r10, 0x80"),
    (47, 2, "jb +58"),
    (49, 4, "shr r10, 0x7"),
    (53, 3, "inc rcx"),
    (56, 2, "jmp +40"),
    (58, 3, "add r9, rcx"),
    (61, 2, "jb +69"),
    (63, 3, "mov qword ptr [rdx], r9"),
    (66, 2, "xor eax, eax"),
    (68, 1, "ret"),
    (69, 5, "mov eax, 0x5"),
    (74, 1, "ret"),
)


def model_image(root, isa):
    model, width, name = {
        "arm64": ("ARM64", 4, "words"),
        "x86_64": ("X86_64", 1, "image"),
        "riscv64": ("RISCV64", None, "sites"),
    }[isa]
    source = (root / "lean" / "Models" / f"PBSize{model}.lean").read_text()
    if width is None:
        pattern = r"⟨\d+, \.(base|compressed) (0x[0-9a-f]+),"
        items = re.findall(pattern, source)
        if not items:
            raise ValueError("missing RISC-V instruction sites")
        return b"".join(int(word, 16).to_bytes(4 if kind == "base" else 2, "little")
                        for kind, word in items)
    match = re.search(rf"def {name} : List .* :=\s*\[([^]]+)\]", source)
    if not match:
        raise ValueError(f"missing {model} instruction image")
    return b"".join(int(word, 16).to_bytes(width, "little")
                    for word in re.findall(r"0x[0-9a-fA-F]+", match[1]))


def direct_calls(runner, objdump, leaf, adapter, adapter_size):
    listing = subprocess.check_output([objdump, "-d", str(runner)], text=True)
    calls = {leaf: [], adapter: []}
    pattern = re.compile(
        r"^\s*([0-9a-f]+):\s+(?:[0-9a-f]{2,8}\s+)+(?:callq?|bl|jal)\s+"
        r"(?:ra,\s*)?(0x[0-9a-f]+)(?:\s|$)", re.MULTILINE)
    for source, target in pattern.findall(listing):
        address = int(target, 16)
        if address in calls:
            calls[address].append(int(source, 16))
    if len(calls[leaf]) != 1 or not adapter <= calls[leaf][0] < adapter + adapter_size:
        raise ValueError(f"{runner}: expected one checked-leaf call from the adapter")
    if len(calls[adapter]) != 21:
        raise ValueError(f"{runner}: expected 21 calls to the scalar adapter, got {len(calls[adapter])}")
    return calls[leaf][0] - adapter, [address - adapter for address in calls[adapter]]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("target", choices=TARGETS)
    parser.add_argument("--runner", type=Path)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--model-root", type=Path, default=ROOT)
    source.add_argument("--model", type=Path, help="Instruction bytes exported by the independent Lean closure")
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    os_name, isa = args.target.split("-", 1)
    runner = args.runner or ROOT / "build" / args.target / ("runner.exe" if os_name == "windows" else "runner")
    if args.model:
        model = json.loads(args.model.read_text())
        if set(model) != {"arm64", "x86_64", "riscv64"}:
            raise ValueError("expected independently exported images for all three ISAs")
        expected = bytes(model[isa])
    else:
        expected = model_image(args.model_root, isa)
    leaf = linked_address(runner, args.target, len(expected), args.nm, LEAF)
    actual = text_bytes(runner, leaf, len(expected), args.objdump)
    if actual != expected:
        raise ValueError(f"{args.target}: linked bytes differ at {leaf:#x}")
    adapter = linked_address(runner, args.target, 1, args.nm, ADAPTER)
    adapter_size = {"arm64": 120, "x86_64": 98, "riscv64": 94}[isa]
    pointer_call, callers = direct_calls(runner, args.objdump, leaf, adapter, adapter_size)
    result = {
        "target": args.target,
        "entry": LEAF,
        "address": leaf,
        "image_bytes": len(actual),
        "image_sha256": hashlib.sha256(actual).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "adapter": adapter,
        "adapter_call_offset": pointer_call,
        "adapter_caller_offsets": callers,
    }
    if isa == "x86_64":
        result["decoded_instructions"] = check_x86_disassembly(
            runner, leaf, len(actual), args.objdump, X86_INSTRUCTIONS)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
