#!/usr/bin/env python3
"""Check the linked RpcMsg, its full call tree and caller setup."""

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
ENTRY = "libp2p_rpc_msg"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 253, "x86_64": 250, "riscv64": 252}
CALLEES = {
    "arm64": [
        ("libp2p_rpc_msg", "pb_next", "libp2p_pb_next", 148, -29872),
        ("libp2p_rpc_msg", "hash", "libp2p_hash", 384, -112480),
        ("libp2p_rpc_msg", "topic_find", "libp2p_topic_find", 400, -65856),
        ("libp2p_rpc_msg", "score_invalid", "libp2p_score_invalid", 516, -22832),
        ("libp2p_rpc_msg", "heap_alloc", "libp2p_heap_alloc", 688, -15392),
    ],
    "x86_64": [
        ("libp2p_rpc_msg", "pb_next", "libp2p_pb_next", 175, -33984),
        ("libp2p_rpc_msg", "hash", "libp2p_hash", 489, -120272),
        ("libp2p_rpc_msg", "topic_find", "libp2p_topic_find", 515, -72176),
        ("libp2p_rpc_msg", "score_invalid", "libp2p_score_invalid", 656, -26368),
        ("libp2p_rpc_msg", "heap_alloc", "libp2p_heap_alloc", 854, -17904),
    ],
    "riscv64": [
        ("libp2p_rpc_msg", "pb_next", "libp2p_pb_next", 144, -528),
        ("libp2p_rpc_msg", "hash", "libp2p_hash", 368, -63776),
        ("libp2p_rpc_msg", "topic_find", "libp2p_topic_find", 384, -28704),
        ("libp2p_rpc_msg", "score_invalid", "libp2p_score_invalid", 540, 4752),
        ("libp2p_rpc_msg", "heap_alloc", "libp2p_heap_alloc", 700, 10736),
    ],
}

CALLERS = {
    "arm64": {
        "libp2p_rpc_handle": ("a9b57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (312, "f100093f 54000161 cb1b0021 f90043e0 f90047e1 f9004be2 aa1b03e0 910203e1 f9400782 91004383", "17ffffcf f1000d3f"),
        )),
    },
    "x86_64": {
        "libp2p_rpc_handle": ("53 55", (
            (338, "4983f902 752c 4c29fe 48897c2440 4889742448 4889542450 4c89ff 488d742440 498b5608 498d4e10", "e925ffffff 4983f903"),
        )),
    },
    "riscv64": {
        "libp2p_rpc_handle": ("7131 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea", (
            (228, "4289 02531063 419585b3 e92a ed2e f132 8566 090c 008d3603 010d0693", "bf8d 428d"),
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
    (107, 'mov qword ptr [rsp + 0x58], r10'),
    (112, 'mov qword ptr [rsp + 0x78], r10'),
    (117, 'mov qword ptr [rsp + 0x80], r10'),
    (125, 'mov rdi, qword ptr [rsp + 0x10]'),
    (130, 'mov r8, qword ptr [rsp + 0x38]'),
    (135, 'add rdi, r8'),
    (138, 'and rdi, -0x8'),
    (142, 'and r8, 0x7'),
    (146, 'mov qword ptr [rsp + 0x90], r8'),
    (154, 'mov r9, qword ptr [rsp + 0x40]'),
    (159, 'mov qword ptr [rsp + 0x98], r9'),
    (167, 'lea rsi, [rsp + 0x90]'),
    (175, 'call', -33984),
    (180, 'mov r8, qword ptr [rsp + 0x90]'),
    (188, 'cmp r8, 0x0'),
    (192, 'je', 380),
    (198, 'cmp r8, 0x1'),
    (202, 'jne', 1211),
    (208, 'mov r8, qword ptr [rsp + 0x38]'),
    (213, 'mov r9, qword ptr [rsp + 0x40]'),
    (218, 'mov r10, qword ptr [rsp + 0xb8]'),
    (226, 'sub r9, r10'),
    (229, 'mov qword ptr [rsp + 0x40], r9'),
    (234, 'add r10, r8'),
    (237, 'mov qword ptr [rsp + 0x38], r10'),
    (242, 'mov r9, qword ptr [rsp + 0x98]'),
    (250, 'mov r10, qword ptr [rsp + 0xa0]'),
    (258, 'mov r11, qword ptr [rsp + 0xa8]'),
    (266, 'cmp r9, 0x4'),
    (270, 'jne', 311),
    (272, 'cmp r10, 0x2'),
    (276, 'jne', 125),
    (282, 'add r8, r11'),
    (285, 'mov qword ptr [rsp + 0x78], r8'),
    (290, 'mov r11, qword ptr [rsp + 0xb0]'),
    (298, 'mov qword ptr [rsp + 0x80], r11'),
    (306, 'jmp', 125),
    (311, 'cmp r9, 0x2'),
    (315, 'jne', 353),
    (317, 'cmp r10, 0x2'),
    (321, 'jne', 125),
    (327, 'add r8, r11'),
    (330, 'mov qword ptr [rsp + 0x48], r8'),
    (335, 'mov r11, qword ptr [rsp + 0xb0]'),
    (343, 'mov qword ptr [rsp + 0x50], r11'),
    (348, 'jmp', 125),
    (353, 'cmp r9, 0x7'),
    (357, 'jae', 125),
    (363, 'mov r11, 0x1'),
    (370, 'mov qword ptr [rsp + 0x58], r11'),
    (375, 'jmp', 125),
    (380, 'mov r10, qword ptr [rsp + 0x80]'),
    (388, 'cmp r10, 0x0'),
    (392, 'je', 1211),
    (398, 'cmp r10, 0x101'),
    (405, 'jae', 1211),
    (411, 'mov r8, qword ptr [rsp + 0x10]'),
    (416, 'mov r9, qword ptr [rsp + 0x78]'),
    (421, 'add r8, r9'),
    (424, 'lea r9, [rsp + 0xd0]'),
    (432, 'mov qword ptr [rsp + 0xc0], r10'),
    (440, 'movzx r11, byte ptr [r8]'),
    (444, 'mov byte ptr [r9], r11b'),
    (447, 'add r8, 0x1'),
    (451, 'add r9, 0x1'),
    (455, 'sub r10, 0x1'),
    (459, 'cmp r10, 0x0'),
    (463, 'jne', 440),
    (465, 'lea rdi, [rsp + 0xd0]'),
    (473, 'lea rsi, [rsp + 0xc0]'),
    (481, 'lea rdx, [rsp + 0xc8]'),
    (489, 'call', -120272),
    (494, 'mov rdi, qword ptr [rsp + 0x10]'),
    (499, 'lea rsi, [rsp + 0xc0]'),
    (507, 'lea rdx, [rsp + 0x1d0]'),
    (515, 'call', -72176),
    (520, 'mov r8, qword ptr [rsp + 0x1d0]'),
    (528, 'cmp r8, -0x1'),
    (532, 'je', 1211),
    (538, 'mov rdi, qword ptr [rsp + 0x10]'),
    (543, 'mov r10, qword ptr [rdi + 0x540]'),
    (550, 'add r10, rdi'),
    (553, 'mov r11, 0x1c8'),
    (560, 'imul r8, r11'),
    (564, 'add r10, r8'),
    (567, 'mov r11, qword ptr [r10 + 0x8]'),
    (571, 'and r11, 0x1'),
    (575, 'cmp r11, 0x0'),
    (579, 'je', 1211),
    (585, 'mov r8, qword ptr [rsp + 0x58]'),
    (590, 'cmp r8, 0x0'),
    (594, 'jne', 613),
    (596, 'mov r8, qword ptr [rsp + 0x50]'),
    (601, 'mov r9, qword ptr [rdi + 0x2b8]'),
    (608, 'cmp r9, r8'),
    (611, 'jae', 666),
    (613, 'mov rsi, qword ptr [rsp + 0x18]'),
    (618, 'mov r8, qword ptr [rsi]'),
    (621, 'mov qword ptr [rsp + 0x60], r8'),
    (626, 'mov r8, qword ptr [rsp + 0x1d0]'),
    (634, 'mov qword ptr [rsp + 0x68], r8'),
    (639, 'mov r8, 0x1'),
    (646, 'mov qword ptr [rsp + 0x70], r8'),
    (651, 'lea rsi, [rsp + 0x60]'),
    (656, 'call', -26368),
    (661, 'jmp', 1211),
    (666, 'mov r9, qword ptr [rdi + 0x590]'),
    (673, 'add r9, rdi'),
    (676, 'mov r10, qword ptr [rdi + 0x598]'),
    (683, 'mov r8, 0x0'),
    (690, 'cmp r10, 0x0'),
    (694, 'je', 1211),
    (700, 'mov r11, qword ptr [r9]'),
    (703, 'mov rcx, r11'),
    (706, 'shr rcx, 0x20'),
    (710, 'cmp rcx, 0x0'),
    (714, 'je', 730),
    (716, 'add r9, 0x60'),
    (720, 'add r8, 0x1'),
    (724, 'sub r10, 0x1'),
    (728, 'jmp', 690),
    (730, 'mov qword ptr [rsp + 0x60], r9'),
    (735, 'add r11, 0x1'),
    (739, 'shl r11, 0x20'),
    (743, 'or r11, r8'),
    (746, 'mov qword ptr [rsp + 0x68], r11'),
    (751, 'mov rsi, qword ptr [rsp + 0x20]'),
    (756, 'mov r8, qword ptr [rsi]'),
    (759, 'mov r9, qword ptr [rsi + 0x8]'),
    (763, 'mov r10, qword ptr [rsi + 0x10]'),
    (767, 'add r9, r10'),
    (770, 'sub r8, r9'),
    (773, 'mov r11, qword ptr [rsp + 0x80]'),
    (781, 'add r11, 0x3f'),
    (785, 'and r11, -0x8'),
    (789, 'mov rax, 0x1'),
    (796, 'cmp r8, r11'),
    (799, 'jae', 806),
    (801, 'jmp', 1218),
    (806, 'add r9, rsi'),
    (809, 'mov qword ptr [rsp + 0x1e0], r9'),
    (817, 'mov qword ptr [rsp + 0x1e8], r11'),
    (825, 'add r10, r11'),
    (828, 'mov qword ptr [rsp + 0x1f0], r10'),
    (836, 'mov rdi, qword ptr [rsp + 0x10]'),
    (841, 'lea rsi, [rsp + 0x50]'),
    (846, 'lea rdx, [rsp + 0x1d8]'),
    (854, 'call', -17904),
    (859, 'mov r9, qword ptr [rsp + 0x1d8]'),
    (867, 'cmp r9, 0x0'),
    (871, 'je', 1211),
    (877, 'mov r8, qword ptr [rsp + 0x10]'),
    (882, 'add r9, r8'),
    (885, 'mov r10, qword ptr [rsp + 0x50]'),
    (890, 'cmp r10, 0x0'),
    (894, 'je', 929),
    (896, 'mov r11, qword ptr [rsp + 0x48]'),
    (901, 'add r8, r11'),
    (904, 'movzx r11, byte ptr [r8]'),
    (908, 'mov byte ptr [r9], r11b'),
    (911, 'add r8, 0x1'),
    (915, 'add r9, 0x1'),
    (919, 'sub r10, 0x1'),
    (923, 'cmp r10, 0x0'),
    (927, 'jne', 904),
    (929, 'mov r8, qword ptr [rsp + 0x60]'),
    (934, 'mov r9, qword ptr [rsp + 0x68]'),
    (939, 'shr r9, 0x20'),
    (943, 'mov r10, 0x1'),
    (950, 'shl r10, 0x20'),
    (954, 'or r9, r10'),
    (957, 'mov qword ptr [r8], r9'),
    (960, 'mov rsi, qword ptr [rsp + 0x18]'),
    (965, 'mov r9, qword ptr [rsi]'),
    (968, 'mov qword ptr [r8 + 0x8], r9'),
    (972, 'mov r9, qword ptr [rsp + 0x1d0]'),
    (980, 'mov qword ptr [r8 + 0x10], r9'),
    (984, 'mov r9, qword ptr [rsp + 0x1d8]'),
    (992, 'mov qword ptr [r8 + 0x18], r9'),
    (996, 'mov r9, qword ptr [rsp + 0x50]'),
    (1001, 'mov qword ptr [r8 + 0x20], r9'),
    (1005, 'mov rsi, qword ptr [rsp + 0x28]'),
    (1010, 'mov r9, qword ptr [rsi]'),
    (1013, 'mov qword ptr [r8 + 0x28], r9'),
    (1017, 'mov r9, 0x0'),
    (1024, 'mov qword ptr [r8 + 0x30], r9'),
    (1028, 'mov qword ptr [r8 + 0x38], r9'),
    (1032, 'mov qword ptr [r8 + 0x40], r9'),
    (1036, 'mov qword ptr [r8 + 0x48], r9'),
    (1040, 'mov qword ptr [r8 + 0x50], r9'),
    (1044, 'mov qword ptr [r8 + 0x58], r9'),
    (1048, 'mov rsi, qword ptr [rsp + 0x20]'),
    (1053, 'mov r9, qword ptr [rsp + 0x1f0]'),
    (1061, 'mov qword ptr [rsi + 0x10], r9'),
    (1065, 'mov r8, qword ptr [rsp + 0x1e0]'),
    (1073, 'mov r10, qword ptr [rsp + 0x1e8]'),
    (1081, 'mov qword ptr [r8], r10'),
    (1084, 'mov r9, 0x10'),
    (1091, 'mov qword ptr [r8 + 0x8], r9'),
    (1095, 'mov r9, qword ptr [rsp + 0x68]'),
    (1100, 'mov qword ptr [r8 + 0x10], r9'),
    (1104, 'mov r9, qword ptr [rsp + 0x30]'),
    (1109, 'mov qword ptr [r8 + 0x18], r9'),
    (1113, 'mov r9, qword ptr [rsp + 0x1d8]'),
    (1121, 'mov qword ptr [r8 + 0x20], r9'),
    (1125, 'mov r9, qword ptr [rsp + 0x50]'),
    (1130, 'mov qword ptr [r8 + 0x28], r9'),
    (1134, 'mov r9, qword ptr [rsp + 0x80]'),
    (1142, 'mov qword ptr [r8 + 0x30], r9'),
    (1146, 'add r10, r8'),
    (1149, 'mov r9, 0x0'),
    (1156, 'sub r10, 0x8'),
    (1160, 'mov qword ptr [r10], r9'),
    (1163, 'mov r9, r8'),
    (1166, 'add r9, 0x38'),
    (1170, 'lea r8, [rsp + 0xd0]'),
    (1178, 'mov r10, qword ptr [rsp + 0x80]'),
    (1186, 'movzx r11, byte ptr [r8]'),
    (1190, 'mov byte ptr [r9], r11b'),
    (1193, 'add r8, 0x1'),
    (1197, 'add r9, 0x1'),
    (1201, 'sub r10, 0x1'),
    (1205, 'cmp r10, 0x0'),
    (1209, 'jne', 1186),
    (1211, 'mov rax, 0x0'),
    (1218, 'add rsp, 0x288'),
    (1225, 'ret'),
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "rpc-msg-test.o":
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
    entry = vector_address(runner, system, nm, "_test_rpc_msg" if system == "macos" else "test_rpc_msg")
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
