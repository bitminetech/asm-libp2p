#!/usr/bin/env python3
"""Check the linked RpcSub, its full call tree and caller setup."""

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
ENTRY = "libp2p_rpc_sub"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 242, "x86_64": 239, "riscv64": 235}
CALLEES = {
    "arm64": [
        ("libp2p_rpc_sub", "pb_next", "libp2p_pb_next", 144, -28896),
        ("libp2p_rpc_sub", "hash", "libp2p_hash", 412, -111504),
        ("libp2p_rpc_sub", "topic_find", "libp2p_topic_find", 428, -64880),
        ("libp2p_rpc_sub", "peer_topic", "libp2p_peer_topic", 628, -54256),
        ("libp2p_rpc_sub", "mesh_remove", "libp2p_mesh_remove", 860, -47984),
        ("libp2p_mesh_remove", "score_mesh_leave", "libp2p_score_mesh_leave", 12, 12080),
    ],
    "x86_64": [
        ("libp2p_rpc_sub", "pb_next", "libp2p_pb_next", 170, -32816),
        ("libp2p_rpc_sub", "hash", "libp2p_hash", 516, -119104),
        ("libp2p_rpc_sub", "topic_find", "libp2p_topic_find", 542, -71008),
        ("libp2p_rpc_sub", "peer_topic", "libp2p_peer_topic", 774, -60320),
        ("libp2p_rpc_sub", "mesh_remove", "libp2p_mesh_remove", 1046, -53152),
        ("libp2p_mesh_remove", "score_mesh_leave", "libp2p_score_mesh_leave", 13, 13056),
    ],
    "riscv64": [
        ("libp2p_rpc_sub", "pb_next", "libp2p_pb_next", 140, -22928),
        ("libp2p_rpc_sub", "hash", "libp2p_hash", 384, -86176),
        ("libp2p_rpc_sub", "topic_find", "libp2p_topic_find", 400, -51104),
        ("libp2p_rpc_sub", "peer_topic", "libp2p_peer_topic", 580, -42880),
        ("libp2p_rpc_sub", "mesh_remove", "libp2p_mesh_remove", 836, -38400),
        ("libp2p_mesh_remove", "score_mesh_leave", "libp2p_score_mesh_leave", 16, 21200),
        ("libp2p_score_mesh_leave", "decay", "libp2p_decay", 580, -11312),
    ],
}

CALLERS = {
    "arm64": {
        "libp2p_rpc_handle": ("a9b57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (264, 'f100053f 54000161 cb1b0021 f90043e0 f90047e1 f9004be2 aa1b03e0 910203e1 f9400782 91004383', '17ffffdb f100093f'),
        )),
    },
    "x86_64": {
        "libp2p_rpc_handle": ("53 55", (
            (288, '4983f901 752c 4c29fe 48897c2440 4889742448 4889542450 4c89ff 488d742440 498b5608 498d4e10', 'e957ffffff 4983f902'),
        )),
    },
    "riscv64": {
        "libp2p_rpc_handle": ("7131 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea", (
            (194, '4285 02531063 419585b3 e92a ed2e f132 8566 090c 008d3603 010d0693', 'bf51 4289'),
        )),
    },
}

X86_DECODE = (
    (0, 'sub rsp, 0x288'),
    (7, 'mov qword ptr [rsp + 0x10], rdi'),
    (12, 'mov qword ptr [rsp + 0x18], rsi'),
    (17, 'mov qword ptr [rsp + 0x20], rdx'),
    (22, 'mov qword ptr [rsp + 0x28], rcx'),
    (27, 'mov r9, qword ptr [rsi]'),
    (30, 'mov r8, qword ptr [rdi + 0x530]'),
    (37, 'add r8, rdi'),
    (40, 'mov r10, r9'),
    (43, 'mov r11, 0xb8'),
    (50, 'imul r10, r11'),
    (54, 'add r8, r10'),
    (57, 'mov r10, qword ptr [r8]'),
    (60, 'shl r10, 0x20'),
    (64, 'or r10, r9'),
    (67, 'mov qword ptr [rsp + 0x30], r10'),
    (72, 'mov r8, qword ptr [rsi + 0x8]'),
    (76, 'mov qword ptr [rsp + 0x38], r8'),
    (81, 'mov r9, qword ptr [rsi + 0x10]'),
    (85, 'mov qword ptr [rsp + 0x40], r9'),
    (90, 'mov r10, 0x0'),
    (97, 'mov qword ptr [rsp + 0x48], r10'),
    (102, 'mov qword ptr [rsp + 0x50], r10'),
    (107, 'mov qword ptr [rsp + 0x78], r10'),
    (112, 'mov qword ptr [rsp + 0x80], r10'),
    (120, 'mov rdi, qword ptr [rsp + 0x10]'),
    (125, 'mov r8, qword ptr [rsp + 0x38]'),
    (130, 'add rdi, r8'),
    (133, 'and rdi, -0x8'),
    (137, 'and r8, 0x7'),
    (141, 'mov qword ptr [rsp + 0x90], r8'),
    (149, 'mov r9, qword ptr [rsp + 0x40]'),
    (154, 'mov qword ptr [rsp + 0x98], r9'),
    (162, 'lea rsi, [rsp + 0x90]'),
    (170, 'call', -32816),
    (175, 'mov r8, qword ptr [rsp + 0x90]'),
    (183, 'cmp r8, 0x0'),
    (187, 'je', 407),
    (193, 'cmp r8, 0x1'),
    (197, 'jne', 1146),
    (203, 'mov r8, qword ptr [rsp + 0x38]'),
    (208, 'mov r9, qword ptr [rsp + 0x40]'),
    (213, 'mov r10, qword ptr [rsp + 0xb8]'),
    (221, 'sub r9, r10'),
    (224, 'mov qword ptr [rsp + 0x40], r9'),
    (229, 'add r10, r8'),
    (232, 'mov qword ptr [rsp + 0x38], r10'),
    (237, 'mov r9, qword ptr [rsp + 0x98]'),
    (245, 'mov r10, qword ptr [rsp + 0xa0]'),
    (253, 'mov r11, qword ptr [rsp + 0xa8]'),
    (261, 'cmp r9, 0x2'),
    (265, 'jne', 306),
    (267, 'cmp r10, 0x2'),
    (271, 'jne', 120),
    (277, 'add r8, r11'),
    (280, 'mov qword ptr [rsp + 0x78], r8'),
    (285, 'mov r11, qword ptr [rsp + 0xb0]'),
    (293, 'mov qword ptr [rsp + 0x80], r11'),
    (301, 'jmp', 120),
    (306, 'cmp r10, 0x0'),
    (310, 'jne', 120),
    (316, 'cmp r9, 0x1'),
    (320, 'jne', 345),
    (322, 'cmp r11, 0x0'),
    (326, 'je', 335),
    (328, 'mov r11, 0x1'),
    (335, 'mov qword ptr [rsp + 0x48], r11'),
    (340, 'jmp', 120),
    (345, 'cmp r11, 0x0'),
    (349, 'je', 120),
    (355, 'cmp r9, 0x3'),
    (359, 'jne', 378),
    (361, 'mov r11, 0x18'),
    (368, 'mov qword ptr [rsp + 0x50], r11'),
    (373, 'jmp', 120),
    (378, 'cmp r9, 0x4'),
    (382, 'jne', 120),
    (388, 'mov r11, qword ptr [rsp + 0x50]'),
    (393, 'or r11, 0x10'),
    (397, 'mov qword ptr [rsp + 0x50], r11'),
    (402, 'jmp', 120),
    (407, 'mov r10, qword ptr [rsp + 0x80]'),
    (415, 'cmp r10, 0x0'),
    (419, 'je', 1146),
    (425, 'cmp r10, 0x101'),
    (432, 'jae', 1146),
    (438, 'mov r8, qword ptr [rsp + 0x10]'),
    (443, 'mov r9, qword ptr [rsp + 0x78]'),
    (448, 'add r8, r9'),
    (451, 'lea r9, [rsp + 0xd0]'),
    (459, 'mov qword ptr [rsp + 0xc0], r10'),
    (467, 'movzx r11, byte ptr [r8]'),
    (471, 'mov byte ptr [r9], r11b'),
    (474, 'add r8, 0x1'),
    (478, 'add r9, 0x1'),
    (482, 'sub r10, 0x1'),
    (486, 'cmp r10, 0x0'),
    (490, 'jne', 467),
    (492, 'lea rdi, [rsp + 0xd0]'),
    (500, 'lea rsi, [rsp + 0xc0]'),
    (508, 'lea rdx, [rsp + 0xc8]'),
    (516, 'call', -119104),
    (521, 'mov rdi, qword ptr [rsp + 0x10]'),
    (526, 'lea rsi, [rsp + 0xc0]'),
    (534, 'lea rdx, [rsp + 0x1d0]'),
    (542, 'call', -71008),
    (547, 'mov r8, qword ptr [rsp + 0x1d0]'),
    (555, 'cmp r8, -0x1'),
    (559, 'jne', 641),
    (561, 'mov r10, qword ptr [rsp + 0x48]'),
    (566, 'cmp r10, 0x0'),
    (570, 'je', 1146),
    (576, 'mov rdi, qword ptr [rsp + 0x10]'),
    (581, 'mov r9, qword ptr [rdi + 0x540]'),
    (588, 'add r9, rdi'),
    (591, 'mov r10, qword ptr [rdi + 0x548]'),
    (598, 'mov r8, 0x0'),
    (605, 'cmp r10, 0x0'),
    (609, 'je', 1146),
    (615, 'mov r11, qword ptr [r9]'),
    (618, 'cmp r11, 0x0'),
    (622, 'je', 641),
    (624, 'add r9, 0x1c8'),
    (631, 'add r8, 0x1'),
    (635, 'sub r10, 0x1'),
    (639, 'jmp', 605),
    (641, 'mov rdi, qword ptr [rsp + 0x10]'),
    (646, 'mov rsi, qword ptr [rsp + 0x18]'),
    (651, 'mov r9, qword ptr [rsi]'),
    (654, 'mov r10, qword ptr [rdi + 0x548]'),
    (661, 'imul r9, r10'),
    (665, 'add r9, r8'),
    (668, 'shl r9, 0x6'),
    (672, 'mov r10, qword ptr [rdi + 0x550]'),
    (679, 'add r9, r10'),
    (682, 'add r9, rdi'),
    (685, 'mov qword ptr [rsp + 0x60], r9'),
    (690, 'mov r11, 0x1c8'),
    (697, 'imul r8, r11'),
    (701, 'mov r10, qword ptr [rdi + 0x540]'),
    (708, 'add r8, r10'),
    (711, 'add r8, rdi'),
    (714, 'mov qword ptr [rsp + 0x68], r8'),
    (719, 'mov r10, qword ptr [r9]'),
    (722, 'and r10, 0x1'),
    (726, 'mov r11, qword ptr [rsp + 0x48]'),
    (731, 'cmp r10, r11'),
    (734, 'jne', 751),
    (736, 'cmp r11, 0x0'),
    (740, 'je', 1146),
    (746, 'jmp', 974),
    (751, 'mov qword ptr [rsp + 0x38], r11'),
    (756, 'mov rdi, qword ptr [rsp + 0x20]'),
    (761, 'lea rsi, [rsp + 0xb0]'),
    (769, 'lea rdx, [rsp + 0x30]'),
    (774, 'call', -60320),
    (779, 'cmp rax, 0x0'),
    (783, 'jne', 1153),
    (789, 'mov r10, qword ptr [rsp + 0x48]'),
    (794, 'cmp r10, 0x0'),
    (798, 'je', 1006),
    (804, 'mov r10, qword ptr [rsp + 0x1d0]'),
    (812, 'cmp r10, -0x1'),
    (816, 'jne', 951),
    (822, 'mov r8, qword ptr [rsp + 0x68]'),
    (827, 'mov r11, 0x1'),
    (834, 'mov qword ptr [r8], r11'),
    (837, 'mov r11, 0x0'),
    (844, 'mov qword ptr [r8 + 0x8], r11'),
    (848, 'mov r10, qword ptr [rsp + 0x80]'),
    (856, 'mov qword ptr [r8 + 0x10], r10'),
    (860, 'mov r10, qword ptr [rsp + 0xc8]'),
    (868, 'mov qword ptr [r8 + 0x18], r10'),
    (872, 'mov r9, r8'),
    (875, 'add r9, 0x20'),
    (879, 'mov r10, 0x35'),
    (886, 'mov qword ptr [r9], r11'),
    (889, 'add r9, 0x8'),
    (893, 'sub r10, 0x1'),
    (897, 'cmp r10, 0x0'),
    (901, 'jne', 886),
    (903, 'mov r9, r8'),
    (906, 'add r9, 0x20'),
    (910, 'lea r8, [rsp + 0xd0]'),
    (918, 'mov r10, qword ptr [rsp + 0x80]'),
    (926, 'movzx r11, byte ptr [r8]'),
    (930, 'mov byte ptr [r9], r11b'),
    (933, 'add r8, 0x1'),
    (937, 'add r9, 0x1'),
    (941, 'sub r10, 0x1'),
    (945, 'cmp r10, 0x0'),
    (949, 'jne', 926),
    (951, 'mov r8, qword ptr [rsp + 0x68]'),
    (956, 'mov r9, qword ptr [r8 + 0x138]'),
    (963, 'add r9, 0x1'),
    (967, 'mov qword ptr [r8 + 0x138], r9'),
    (974, 'mov r9, qword ptr [rsp + 0x60]'),
    (979, 'mov r10, qword ptr [r9]'),
    (982, 'and r10, -0x19'),
    (986, 'mov r11, qword ptr [rsp + 0x50]'),
    (991, 'or r10, r11'),
    (994, 'or r10, 0x1'),
    (998, 'mov qword ptr [r9], r10'),
    (1001, 'jmp', 1146),
    (1006, 'mov rdi, qword ptr [rsp + 0x60]'),
    (1011, 'mov r10, qword ptr [rdi]'),
    (1014, 'and r10, 0x2'),
    (1018, 'cmp r10, 0x0'),
    (1022, 'je', 1051),
    (1024, 'mov rsi, qword ptr [rsp + 0x68]'),
    (1029, 'mov rdx, qword ptr [rsp + 0x28]'),
    (1034, 'mov rcx, qword ptr [rsp + 0x10]'),
    (1039, 'add rcx, 0x398'),
    (1046, 'call', -53152),
    (1051, 'mov rdi, qword ptr [rsp + 0x60]'),
    (1056, 'mov rsi, qword ptr [rsp + 0x68]'),
    (1061, 'mov r8, qword ptr [rdi]'),
    (1064, 'mov r9, r8'),
    (1067, 'shr r9, 0x2'),
    (1071, 'and r9, 0x1'),
    (1075, 'mov r10, qword ptr [rsi + 0x128]'),
    (1082, 'sub r10, r9'),
    (1085, 'mov qword ptr [rsi + 0x128], r10'),
    (1092, 'and r8, -0x20'),
    (1096, 'mov qword ptr [rdi], r8'),
    (1099, 'mov r9, qword ptr [rsi + 0x138]'),
    (1106, 'sub r9, 0x1'),
    (1110, 'mov qword ptr [rsi + 0x138], r9'),
    (1117, 'mov r8, qword ptr [rsi + 0x8]'),
    (1121, 'mov r11, qword ptr [rsi + 0x120]'),
    (1128, 'or r8, r11'),
    (1131, 'or r8, r10'),
    (1134, 'or r8, r9'),
    (1137, 'cmp r8, 0x0'),
    (1141, 'jne', 1146),
    (1143, 'mov qword ptr [rsi], r8'),
    (1146, 'mov rax, 0x0'),
    (1153, 'add rsp, 0x288'),
    (1160, 'ret'),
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "rpc-sub-test.o":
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
    entry = vector_address(runner, system, nm, "_test_rpc_sub" if system == "macos" else "test_rpc_sub")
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

    origins = {ENTRY: address(ENTRY, len(model["frame"]))}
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
    image = bytes(images[isa]["frame"])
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
