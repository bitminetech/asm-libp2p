#!/usr/bin/env python3
"""Bind the checked ACK code to the real lookup, dispatch, and vector edges."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[2]
LOOKUP = runpy.run_path(str(ROOT / "verification/qstream-of/check-linked.py"))
RELOCATION = runpy.run_path(str(ROOT / "verification/decay/check-linked.py"))["RELOCATION"]
ENTRY = "libp2p_q_acked"
DISPATCH = "libp2p_quic_action"
BRIDGE = "test_libp2p_q_acked"
DISPATCH_BRIDGE = BRIDGE + "_dispatch"

# Prefix includes the original kind load. Suffix includes the ACK kind guard,
# the aligned private copy, and the shared frame restoration.
DISPATCH_PREFIX = {
    'x86_64': '53 55 4154 4155 4156 4157 4881ec08010000 488b4708 4883f801',
    'arm64': 'a9ac7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb f9400409 f100053f',
    'riscv64': '714d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 00853283 4305',
}

DISPATCH_SUFFIX = {
    'x86_64': (742, '4883f80a 751f 488b4710 488b4f18 4889442420 48894c2428 488d7c2420 4c89fe ? 4881c408010000 415f 415e 415d 415c 5d 5b c3'),
    'arm64': (624, 'f100293f 540000e1 f9400809 f9400c0a a9062be9 910183e0 aa1b03e1 ? a94573fb a9446bf9 a94363f7 a9425bf5 a94153f3 a8d47bfd d65f03c0'),
    'riscv64': (586, '4329 00629c63 01053283 01853303 f896 fc9a 1888 85e6 ? 6082 6422 64c2 6962 7982 7a22 7ac2 7b62 6b86 6c26 6cc6 6d66 7d86 6171 8082'),
}

X86_DECODE = (
    (0, 1, 'push rbx'),
    (1, 1, 'push rbp'),
    (2, 2, 'push r12'),
    (4, 2, 'push r13'),
    (6, 2, 'push r14'),
    (8, 2, 'push r15'),
    (10, 4, 'sub rsp, 0x38'),
    (14, 3, 'mov rbx, rdi'),
    (17, 3, 'mov r12, rsi'),
    (20, 3, 'mov rdi, qword ptr [rbx]'),
    (23, 5, 'mov qword ptr [rsp + 0x20], rdi'),
    (28, 3, 'mov rdi, r12'),
    (31, 5, 'lea rsi, [rsp + 0x20]'),
    (36, 5, 'lea rdx, [rsp + 0x28]'),
    (41, 5, 'call'),
    (46, 5, 'mov rax, qword ptr [rsp + 0x28]'),
    (51, 3, 'test rax, rax'),
    (54, 2, 'je'),
    (56, 3, 'add rax, r12'),
    (59, 7, 'mov rcx, qword ptr [rax + 0x168]'),
    (66, 4, 'mov rdx, qword ptr [rbx + 0x8]'),
    (70, 3, 'cmp rdx, rcx'),
    (73, 4, 'cmova rdx, rcx'),
    (77, 3, 'sub rcx, rdx'),
    (80, 7, 'mov qword ptr [rax + 0x168], rcx'),
    (87, 2, 'xor eax, eax'),
    (89, 4, 'add rsp, 0x38'),
    (93, 2, 'pop r15'),
    (95, 2, 'pop r14'),
    (97, 2, 'pop r13'),
    (99, 2, 'pop r12'),
    (101, 1, 'pop rbp'),
    (102, 1, 'pop rbx'),
    (103, 1, 'ret'),
)

CALL = {"arm64": (56, 4, 0x94000000), "riscv64": (42, 4, 0x000000ef),
        "x86_64": (41, 5, 0x00000000e8)}


def vector_address(runner, system, nm, symbol):
    if system != "macos":
        return LOOKUP["vector_address"](runner, system, nm, symbol)
    link_map = runner.with_suffix(".map").read_text()
    objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", link_map, re.M))
    matches = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                         + re.escape(symbol) + r"$", link_map, re.M)
    if len(matches) != 1 or Path(objects.get(matches[0][1], "")).name != "q-acked-test.o":
        raise ValueError(f"{runner}: expected one definition of {symbol} in q-acked-test.o")
    return int(matches[0][0], 16)


def target_of(op):
    match = LOOKUP["LOCAL"].match(op)
    if match and match[1].startswith(("b", "j", "call")):
        return match[1].removesuffix("q"), int(match[2], 16)
    return None, None


def verify(args, runner, isa, image, lookup_image, vector):
    system = args.target.split("-")[0]
    listing = LOOKUP["disassembly"](runner, args.objdump, isa)
    index = {pc: i for i, (pc, _, _) in enumerate(listing)}
    rows = {pc: (raw, op) for pc, raw, op in listing}

    def address(symbol, size=1):
        if vector:
            return vector_address(runner, system, args.nm, symbol)
        return LOOKUP["linked_address"](runner, args.target, size, args.nm, symbol)

    entry = address(ENTRY, len(image))
    lookup = address(LOOKUP["LEAF"], len(lookup_image))
    caller = address(DISPATCH)
    actual = LOOKUP["text_bytes"](runner, entry, len(image), args.objdump)
    offset, width, zero_relocation = CALL[isa]
    call = actual[offset:offset + width]
    if RELOCATION["call_target"](isa, entry + offset, call) != lookup:
        raise ValueError(f"{runner}: ACK call does not link to QStreamOf")
    canonical = actual[:offset] + zero_relocation.to_bytes(width, "little") + actual[offset + width:]
    if canonical != image:
        raise ValueError(f"{runner}: ACK instruction image differs from Lean")
    if LOOKUP["text_bytes"](runner, lookup, len(lookup_image), args.objdump) != lookup_image:
        raise ValueError(f"{runner}: lookup instruction image differs from Lean")

    if isa == "x86_64":
        decoded = []
        for pc, raw, operation in listing[index[entry]:index[entry] + len(X86_DECODE)]:
            if pc - entry in {41, 54}:
                branch, destination = target_of(operation)
                if destination != (lookup if pc - entry == 41 else entry + 87):
                    raise ValueError(f"{runner}: incorrect ACK branch at {pc:#x}")
                operation = branch
            decoded.append((pc - entry, len(raw) // 2, operation))
        if tuple(decoded) != X86_DECODE:
            raise ValueError(f"{runner}: x86 ACK decode differs: {decoded}")

    prefix = DISPATCH_PREFIX[isa].split()
    if [raw for _, raw, _ in listing[index[caller]:index[caller] + len(prefix)]] != prefix:
        raise ValueError(f"{runner}: ACK dispatcher frame or kind load differs")
    start, suffix = DISPATCH_SUFFIX[isa]
    suffix = suffix.split()
    end = index[caller + start] + len(suffix)
    caller_edge = None
    for (pc, raw, op), expected in zip(listing[index[caller + start]:end], suffix, strict=True):
        if expected == "?":
            caller_edge = pc
            branch, destination = target_of(op)
            if branch not in {"bl", "call", "jal"} or destination != entry:
                raise ValueError(f"{runner}: dispatcher must call ACK")
        elif raw != expected:
            raise ValueError(f"{runner}: dispatcher encoding at {pc-caller:#x} differs")
    expected_edges = {caller_edge}
    if vector:
        no_prefix = "_" if system == "macos" else ""
        bridge = address(no_prefix + BRIDGE)
        dispatch_bridge = address(no_prefix + DISPATCH_BRIDGE)
        branch, destination = target_of(rows[bridge][1])
        if branch not in {"b", "j", "jmp"} or destination != entry:
            raise ValueError(f"{runner}: ACK vector must tail-call ACK")
        bridge_ops = listing[index[dispatch_bridge]:]
        vector_edges = []
        for _, _, op in bridge_ops:
            if op in {"ret", "retq"}:
                break
            branch, destination = target_of(op)
            if branch in {"bl", "call", "jal"}:
                vector_edges.append(destination)
        if vector_edges != [caller]:
            raise ValueError(f"{runner}: dispatch vector must call the production dispatcher")
        expected_edges.add(bridge)
    observed_edges = {pc for pc, _, op in listing
                      if not entry <= pc < entry + len(image)
                      and (dest := target_of(op)[1]) is not None
                      and entry <= dest < entry + len(image)}
    if observed_edges != expected_edges:
        raise ValueError(f"{runner}: unexpected ACK entry edges {observed_edges}")
    evidence = {
        "caller_offset": caller_edge - caller,
        "lookup_offset": offset,
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
    }
    if not vector:
        evidence["lookup_edges"] = LOOKUP["check_callers"](
            runner, args.target, isa, lookup, len(lookup_image), args.nm, listing
        )
    return evidence


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=LOOKUP["TARGETS"])
    parser.add_argument("--runner", required=True, type=Path)
    parser.add_argument("--vectors", required=True, type=Path)
    parser.add_argument("--model", required=True, type=Path)
    parser.add_argument("--lookup-model", required=True, type=Path)
    parser.add_argument("--objdump", default="llvm-objdump")
    parser.add_argument("--nm", default="llvm-nm")
    args = parser.parse_args()
    _, isa = args.target.split("-", 1)
    image = bytes(json.loads(args.model.read_text())[isa])
    lookup_image = bytes(json.loads(args.lookup_model.read_text())[isa])
    print(json.dumps({
        "target": args.target,
        "ordinary": verify(args, args.runner, isa, image, lookup_image, False),
        "vectors": verify(args, args.vectors, isa, image, lookup_image, True),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
