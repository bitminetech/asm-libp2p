#!/usr/bin/env python3
"""Check the linked PeerScore, its full call tree and caller setup."""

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
relocation = runpy.run_path(str(ROOT / "verification/mplex-header/check-linked.py"))
call_target = relocation["call_target"]
ENTRY = "libp2p_score"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 139, "x86_64": 182, "riscv64": 166}
CALLEES = {
    "arm64": [
        ("libp2p_score", "peer_idx", "libp2p_peer_idx", 80, -27584),
        ("libp2p_score", "params", "libp2p_params", 128, -80),
        ("libp2p_score", "pt", "libp2p_pt", 180, -27456),
        ("libp2p_score", "ip_count", "libp2p_ip_count", 436, 560),
    ],
    "x86_64": [
        ("libp2p_score", "peer_idx", "libp2p_peer_idx", 78, -29392),
        ("libp2p_score", "params", "libp2p_params", 141, -64),
        ("libp2p_score", "pt", "libp2p_pt", 217, -29264),
        ("libp2p_score", "ip_count", "libp2p_ip_count", 626, 768),
    ],
    "riscv64": [
        ("libp2p_score", "peer_idx", "libp2p_peer_idx", 108, -20768),
        ("libp2p_score", "params", "libp2p_params", 152, -464),
        ("libp2p_score", "pt", "libp2p_pt", 204, -20640),
        ("libp2p_score", "ip_count", "libp2p_ip_count", 516, 672),
    ],
}

CALLERS = {
    "arm64": {
        "libp2p_score_all": ("a9b97bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (76, "aa1303e0 aa0003e1 aa1b03e0 91004382 910183e3", "fd4033e0 fd005260"),
        )),
        "libp2p_rpc_handle": ("a9b57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (120, "aa1603e0 aa0003e1 aa1b03e0 91004382 910183e3", "fd4033e0 fd41db61"),
        )),
        "libp2p_ctl_graft": ("a9a37bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (488, "aa0003f8 aa0003e1 aa1b03e0 91004382 910183e3", "fd4033e0 1e602008"),
        )),
        "libp2p_ctl_ihave": ("a9a17bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (100, "aa0003f6 aa0003e1 aa1b03e0 91004382 9101c3e3", "fd403be0 fd41d361"),
        )),
        "libp2p_ctl_iwant": ("a9b17bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (100, "aa0003f6 aa0003e1 aa1b03e0 91004382 910183e3", "fd4033e0 fd41d361"),
        )),
    },
    "x86_64": {
        "libp2p_score_all": ("53 55 4154 4155 4156 4157 4883ec38", (
            (60, "4889df 4889fe 4c89ff 498d5610 488d4c2420", "f20f10442420 f20f1183a0000000"),
        )),
        "libp2p_rpc_handle": ("53 55 4154 4155 4156 4157 4883ec78", (
            (120, "4c89ef 4889fe 4c89ff 498d5610 488d4c2420", "f20f10442420 f2410f108fb0030000"),
        )),
        "libp2p_ctl_graft": ("53 55 4154 4155 4156 4157 4881ec98010000", (
            (587, "4889c7 4889fe 4c89ff 498d5610 488d4c2420", "f20f10442420 660f57c9"),
        )),
        "libp2p_ctl_ihave": ("53 55 4154 4155 4156 4157 4881ecb8010000", (
            (104, "4889c7 4889fe 4c89ff 498d5610 488d4c2430", "f20f10442430 f2410f108fa0030000"),
        )),
        "libp2p_ctl_iwant": ("53 55 4154 4155 4156 4157 4881ecb8000000", (
            (104, "4889c7 4889fe 4c89ff 498d5610 488d4c2420", "f20f10442420 f2410f108fa0030000"),
        )),
    },
    "riscv64": {
        "libp2p_score_all": ("7119 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (64, "8526 85aa 8566 010d0613 1894", "3546 b0c8"),
        )),
        "libp2p_rpc_handle": ("7131 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (84, "8552 85aa 8566 010d0613 1894", "3546 3b0cb587"),
        )),
        "libp2p_ctl_graft": ("7105 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (364, "8b2a 85aa 8566 010d0613 1894", "3546 f2000053"),
        )),
        "libp2p_ctl_ihave": ("7101 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (70, "8a2a 85aa 8566 010d0613 0114", "250a 3a0cb587"),
        )),
        "libp2p_ctl_iwant": ("7111 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", (
            (70, "8a2a 85aa 8566 010d0613 1894", "3546 3a0cb587"),
        )),
    },
}

X86_DECODE = (
    (0, 'push rbx'),
    (1, 'push rbp'),
    (2, 'push r12'),
    (4, 'push r13'),
    (6, 'push r14'),
    (8, 'push r15'),
    (10, 'sub rsp, 0x68'),
    (14, 'mov r15, rdi'),
    (17, 'mov rbx, rsi'),
    (20, 'mov r14, rcx'),
    (23, 'mov rax, qword ptr [rdx]'),
    (26, 'mov qword ptr [rsp], rax'),
    (30, 'mov rdi, rsi'),
    (33, 'xorpd xmm0, xmm0'),
    (37, 'movsd qword ptr [rsp + 0x20], xmm0'),
    (43, 'cmp qword ptr [r15 + 0x398], 0x0'),
    (51, 'je', 733),
    (57, 'sub rdi, r15'),
    (60, 'mov qword ptr [rsp + 0x30], rdi'),
    (65, 'mov rdi, r15'),
    (68, 'lea rsi, [rsp + 0x30]'),
    (73, 'lea rdx, [rsp + 0x38]'),
    (78, 'call', -29392),
    (83, 'mov rax, qword ptr [rsp + 0x38]'),
    (88, 'mov rbp, rax'),
    (91, 'xor r12d, r12d'),
    (94, 'mov r13, qword ptr [r15 + 0x548]'),
    (101, 'cmp r12, r13'),
    (104, 'jae', 528),
    (110, 'mov rdi, r12'),
    (113, 'mov qword ptr [rsp + 0x40], rdi'),
    (118, 'mov qword ptr [rsp + 0x50], rsi'),
    (123, 'mov qword ptr [rsp + 0x58], rdx'),
    (128, 'mov rdi, r15'),
    (131, 'lea rsi, [rsp + 0x40]'),
    (136, 'lea rdx, [rsp + 0x48]'),
    (141, 'call', -64),
    (146, 'mov rax, qword ptr [rsp + 0x48]'),
    (151, 'mov rdi, qword ptr [rsp + 0x40]'),
    (156, 'mov rsi, qword ptr [rsp + 0x50]'),
    (161, 'mov rdx, qword ptr [rsp + 0x58]'),
    (166, 'test rax, rax'),
    (169, 'je', 520),
    (175, 'add rax, r15'),
    (178, 'mov qword ptr [rsp + 0x8], rax'),
    (183, 'mov rdi, rbp'),
    (186, 'mov rsi, r12'),
    (189, 'mov qword ptr [rsp + 0x40], rdi'),
    (194, 'mov qword ptr [rsp + 0x48], rsi'),
    (199, 'mov qword ptr [rsp + 0x58], rdx'),
    (204, 'mov rdi, r15'),
    (207, 'lea rsi, [rsp + 0x40]'),
    (212, 'lea rdx, [rsp + 0x50]'),
    (217, 'call', -29264),
    (222, 'mov rax, qword ptr [rsp + 0x50]'),
    (227, 'mov rdi, qword ptr [rsp + 0x40]'),
    (232, 'mov rsi, qword ptr [rsp + 0x48]'),
    (237, 'mov rdx, qword ptr [rsp + 0x58]'),
    (242, 'add rax, r15'),
    (245, 'mov qword ptr [rsp + 0x10], rax'),
    (250, 'mov r11, qword ptr [rsp + 0x8]'),
    (255, 'mov r10, qword ptr [rsp + 0x10]'),
    (260, 'xorpd xmm2, xmm2'),
    (264, 'test qword ptr [r10], 0x2'),
    (271, 'je', 431),
    (277, 'mov r8, qword ptr [rsp]'),
    (281, 'sub r8, qword ptr [r10 + 0x8]'),
    (285, 'mov r9, qword ptr [r11 + 0x10]'),
    (289, 'test r9, r9'),
    (292, 'jne', 300),
    (294, 'mov r9d, 0x1'),
    (300, 'mov rax, r8'),
    (303, 'xor edx, edx'),
    (305, 'div r9'),
    (308, 'test rax, rax'),
    (311, 'jns', 336),
    (313, 'mov rcx, rax'),
    (316, 'and ecx, 0x1'),
    (319, 'shr rax'),
    (322, 'or rax, rcx'),
    (325, 'cvtsi2sd xmm0, rax'),
    (330, 'addsd xmm0, xmm0'),
    (334, 'jmp', 341),
    (336, 'cvtsi2sd xmm0, rax'),
    (341, 'movsd xmm1, qword ptr [r11 + 0x18]'),
    (347, 'ucomisd xmm0, xmm1'),
    (351, 'jp', 361),
    (353, 'jne', 367),
    (355, 'orpd xmm0, xmm1'),
    (359, 'jmp', 371),
    (361, 'addsd xmm0, xmm1'),
    (365, 'jmp', 371),
    (367, 'minsd xmm0, xmm1'),
    (371, 'movsd xmm4, qword ptr [r11 + 0x8]'),
    (377, 'mulsd xmm0, xmm4'),
    (381, 'addsd xmm2, xmm0'),
    (385, 'cmp r8, qword ptr [r11 + 0x58]'),
    (389, 'jbe', 431),
    (391, 'movsd xmm0, qword ptr [r10 + 0x20]'),
    (397, 'movsd xmm1, qword ptr [r11 + 0x48]'),
    (403, 'ucomisd xmm1, xmm0'),
    (407, 'jbe', 431),
    (409, 'subsd xmm1, xmm0'),
    (413, 'mulsd xmm1, xmm1'),
    (417, 'movsd xmm4, qword ptr [r11 + 0x38]'),
    (423, 'mulsd xmm1, xmm4'),
    (427, 'addsd xmm2, xmm1'),
    (431, 'movsd xmm0, qword ptr [r10 + 0x18]'),
    (437, 'movsd xmm4, qword ptr [r11 + 0x20]'),
    (443, 'mulsd xmm0, xmm4'),
    (447, 'addsd xmm2, xmm0'),
    (451, 'movsd xmm0, qword ptr [r10 + 0x28]'),
    (457, 'movsd xmm4, qword ptr [r11 + 0x68]'),
    (463, 'mulsd xmm0, xmm4'),
    (467, 'addsd xmm2, xmm0'),
    (471, 'movsd xmm0, qword ptr [r10 + 0x30]'),
    (477, 'mulsd xmm0, xmm0'),
    (481, 'movsd xmm4, qword ptr [r11 + 0x78]'),
    (487, 'mulsd xmm0, xmm4'),
    (491, 'addsd xmm2, xmm0'),
    (495, 'movsd xmm4, qword ptr [r11]'),
    (500, 'mulsd xmm2, xmm4'),
    (504, 'movsd xmm0, qword ptr [rsp + 0x20]'),
    (510, 'addsd xmm0, xmm2'),
    (514, 'movsd qword ptr [rsp + 0x20], xmm0'),
    (520, 'inc r12'),
    (523, 'jmp', 101),
    (528, 'movsd xmm0, qword ptr [rsp + 0x20]'),
    (534, 'movsd xmm1, qword ptr [r15 + 0x410]'),
    (543, 'xorpd xmm2, xmm2'),
    (547, 'ucomisd xmm1, xmm2'),
    (551, 'jbe', 586),
    (553, 'movsd xmm3, qword ptr [r15 + 0x410]'),
    (562, 'ucomisd xmm0, xmm3'),
    (566, 'jp', 576),
    (568, 'jne', 582),
    (570, 'orpd xmm0, xmm3'),
    (574, 'jmp', 586),
    (576, 'addsd xmm0, xmm3'),
    (580, 'jmp', 586),
    (582, 'minsd xmm0, xmm3'),
    (586, 'movsd xmm1, qword ptr [rbx + 0x78]'),
    (591, 'movsd xmm4, qword ptr [r15 + 0x3e0]'),
    (600, 'mulsd xmm1, xmm4'),
    (604, 'addsd xmm0, xmm1'),
    (608, 'movsd qword ptr [rsp + 0x20], xmm0'),
    (614, 'mov rdi, r15'),
    (617, 'lea rsi, [rbx + 0x60]'),
    (621, 'lea rdx, [rsp + 0x28]'),
    (626, 'call', 768),
    (631, 'mov rax, qword ptr [rsp + 0x28]'),
    (636, 'movsd xmm0, qword ptr [rsp + 0x20]'),
    (642, 'mov rcx, qword ptr [r15 + 0x3f0]'),
    (649, 'cmp rax, rcx'),
    (652, 'jbe', 683),
    (654, 'sub rax, rcx'),
    (657, 'cvtsi2sd xmm1, rax'),
    (662, 'mulsd xmm1, xmm1'),
    (666, 'movsd xmm4, qword ptr [r15 + 0x3e8]'),
    (675, 'mulsd xmm1, xmm4'),
    (679, 'addsd xmm0, xmm1'),
    (683, 'movsd xmm1, qword ptr [rbx + 0x80]'),
    (691, 'movsd xmm2, qword ptr [r15 + 0x400]'),
    (700, 'ucomisd xmm1, xmm2'),
    (704, 'jbe', 737),
    (706, 'subsd xmm1, xmm2'),
    (710, 'mulsd xmm1, xmm1'),
    (714, 'movsd xmm4, qword ptr [r15 + 0x3f8]'),
    (723, 'mulsd xmm1, xmm4'),
    (727, 'addsd xmm0, xmm1'),
    (731, 'jmp', 737),
    (733, 'xorpd xmm0, xmm0'),
    (737, 'movsd qword ptr [r14], xmm0'),
    (742, 'xor eax, eax'),
    (744, 'add rsp, 0x68'),
    (748, 'pop r15'),
    (750, 'pop r14'),
    (752, 'pop r13'),
    (754, 'pop r12'),
    (756, 'pop rbp'),
    (757, 'pop rbx'),
    (758, 'ret'),
)


def decode_x86(leaf, image, listing):
    rows = [(a - leaf, op.split(" #")[0]) for a, _, op in listing if leaf <= a < leaf + len(image)]
    for (off, op), (expected, mnemonic, *dst) in zip(rows, X86_DECODE, strict=True):
        if off != expected:
            raise ValueError(f"unexpected instruction at {off:#x}")
        if dst:
            edge = BRANCH.match(op)
            if not edge or edge[1].removesuffix("q") != mnemonic or int(edge[2], 16) != leaf + dst[0]:
                raise ValueError(f"unexpected edge at {off:#x}: {op}")
        else:
            op = re.sub(r"(?<![a-z0-9_])-?(?:0x[0-9a-f]+|[0-9]+)\b",
                        lambda m: hex(int(m[0], 0)), op)
            if op.replace("0xffffffffffffffff", "-0x1").replace("0xfffffffffffffff8", "-0x8").removesuffix("q") != mnemonic:
                raise ValueError(f"unexpected operands at {off:#x}: {op}")


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for name, (frame, calls) in CALLERS[isa].items():
        origin = linked_address(runner, target, 1, nm, name)
        if isa == "x86_64":
            # Mach-O padding can consume a push in a whole-section linear disassembly.
            expected_frame = bytes.fromhex(frame)
            match = text_bytes(runner, origin, len(expected_frame), objdump) == expected_frame
        else:
            start = positions[origin]
            match = [x[1] for x in listing[start:start + len(frame.split())]] == frame.split()
        if not match:
            raise ValueError(f"{runner}: {name} frame differs")
        for offset, setup, follow in calls:
            pc = origin + offset
            j = positions[pc]
            ins = listing[j]
            if ([x[1] for x in listing[j-len(setup.split()):j]] != setup.split() or
                    [x[1] for x in listing[j+1:j+1+len(follow.split())]] != follow.split() or
                    call_target(isa, pc, text_bytes(runner, pc, len(ins[1])//2, objdump)) != leaf):
                raise ValueError(f"{runner}: {name}+{offset} frame request or continuation changed")
            expected[pc] = name
    edges = []
    for pc, _, op in listing:
        branch = BRANCH.match(op)
        if leaf <= pc < leaf+length or not branch or not leaf <= int(branch[2],16) < leaf+length:
            continue
        if pc not in expected or int(branch[2],16) != leaf or branch[1] not in CALL_OPS:
            raise ValueError(f"{runner}: unexpected edge to frame at {pc:#x}")
        edges.append(dict(caller=expected.pop(pc), address=pc))
    if expected:
        raise ValueError(f"{runner}: missing frame calls {expected}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "score-test.o":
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
    entry = vector_address(runner, system, nm, "_test_score" if system == "macos" else "test_score")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callees(args, model, runner, vector):
    system, isa = args.target.split("-", 1)

    def address(symbol, length):
        if vector:
            return vector_address(runner, system, args.nm, symbol)
        return linked_address(runner, args.target, length, args.nm, symbol)

    origins = {ENTRY: address(ENTRY, len(model["score"]))}
    results = []
    for parent, key, name, offset, distance in CALLEES[isa]:
        image = bytes(model[key])
        child = address(name, len(image))
        site = origins[parent] + offset
        call = text_bytes(runner, site, 5 if isa == "x86_64" else 4, args.objdump)
        if child != origins[parent] + distance or call_target(isa, site, call) != child:
            raise ValueError(f"{runner}: {parent}+{offset} must call {name}")
        if not image or text_bytes(runner, child, len(image), args.objdump) != image:
            raise ValueError(f"{runner}: {name} image mismatch")
        results.append(dict(name=name, address=child, call=site, image_sha256=hashlib.sha256(image).hexdigest()))
        origins[name] = child
    return results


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
        raise ValueError("missing frame model")
    image = bytes(images[isa]["score"])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    callee = check_callees(args, images[isa], runner, False)
    vector_callee = check_callees(args, images[isa], args.vectors_runner, True)
    listing = disassembly(runner, args.objdump, isa)
    decoded = tuple(op for address, _, op in listing if leaf <= address < leaf + len(image))
    if isa == "x86_64":
        decode_x86(leaf, image, listing)
    if len(decoded) != LENGTHS[isa]:
        raise ValueError(f"{runner}: unexpected decoded instructions {decoded}")
    print(json.dumps({
        "target": args.target, "entry": ENTRY, "address": leaf,
        "image_bytes": len(image), "decoded_instructions": len(decoded),
        "image_sha256": hashlib.sha256(image).hexdigest(),
        "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
        "vectors_sha256": hashlib.sha256(args.vectors_runner.read_bytes()).hexdigest(),
        "callee": callee, "vector_callee": vector_callee,
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
