#!/usr/bin/env python3
"""Check the linked RpcPartial, its full call tree and caller setup."""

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
ENTRY = "libp2p_rpc_partial"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 206, "x86_64": 205, "riscv64": 195}
CALLEES = {
    "arm64": [
        ("libp2p_rpc_partial", "pb_next", "libp2p_pb_next", 188, -31712),
        ("libp2p_rpc_partial", "hash", "libp2p_hash", 440, -114320),
        ("libp2p_rpc_partial", "topic_find", "libp2p_topic_find", 456, -67696),
        ("libp2p_rpc_partial", "action", "libp2p_action", 644, -113088),
    ],
    "x86_64": [
        ("libp2p_rpc_partial", "pb_next", "libp2p_pb_next", 233, -36240),
        ("libp2p_rpc_partial", "hash", "libp2p_hash", 560, -122528),
        ("libp2p_rpc_partial", "topic_find", "libp2p_topic_find", 586, -74432),
        ("libp2p_rpc_partial", "action", "libp2p_action", 815, -121296),
    ],
    "riscv64": [
        ("libp2p_rpc_partial", "pb_next", "libp2p_pb_next", 180, -25568),
        ("libp2p_rpc_partial", "hash", "libp2p_hash", 416, -88816),
        ("libp2p_rpc_partial", "topic_find", "libp2p_topic_find", 432, -53744),
        ("libp2p_rpc_partial", "action", "libp2p_action", 612, -87824),
    ],
}

CALLERS = {
    "arm64": {
        "libp2p_rpc_handle": ("a9b57bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", (
            (312, "f100293f 54fffb21 cb1b0021 f90043e0 f90047e1 f9004be2 aa1b03e0 910203e1 f9400782 910263e3", "b5fff9e0 f9404fe0"),
        )),
    },
    "x86_64": {
        "libp2p_rpc_handle": ("53 55", (
            (341, "4983f90a 0f854fffffff 4c29fe 48897c2440 4889742448 4889542450 4c89ff 488d742440 498b5608 488d4c2458", "4885c0 0f851effffff"),
        )),
    },
    "riscv64": {
        "libp2p_rpc_handle": ("7131 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea", (
            (228, "42a9 f85317e3 419585b3 e92a ed2e f132 8566 090c 008d3603 1134", "f92d 752a"),
        )),
    },
}

X86_DECODE = (
    (0, 'sub rsp, 0x1f8'),
    (7, 'mov qword ptr [rsp + 0x10], rdi'),
    (12, 'mov qword ptr [rsp + 0x18], rsi'),
    (17, 'mov qword ptr [rsp + 0x20], rdx'),
    (22, 'mov qword ptr [rsp + 0x28], rcx'),
    (27, 'mov r8, qword ptr [rdi + 0x4c0]'),
    (34, 'cmp r8, 0x0'),
    (38, 'je', 994),
    (44, 'mov r9, qword ptr [rsi]'),
    (47, 'mov r8, qword ptr [rdi + 0x530]'),
    (54, 'add r8, rdi'),
    (57, 'mov r10, r9'),
    (60, 'mov r11, 0xb8'),
    (67, 'imul r10, r11'),
    (71, 'add r8, r10'),
    (74, 'mov r11, qword ptr [r8 + 0x48]'),
    (78, 'and r11, 0x40'),
    (82, 'cmp r11, 0x0'),
    (86, 'je', 994),
    (92, 'mov r10, qword ptr [r8]'),
    (95, 'shl r10, 0x20'),
    (99, 'or r10, r9'),
    (102, 'mov qword ptr [rsp + 0x30], r10'),
    (107, 'mov r8, qword ptr [rsi + 0x8]'),
    (111, 'mov qword ptr [rsp + 0x38], r8'),
    (116, 'mov r9, qword ptr [rsi + 0x10]'),
    (120, 'mov qword ptr [rsp + 0x40], r9'),
    (125, 'mov r10, 0x0'),
    (132, 'mov qword ptr [rsp + 0x48], r10'),
    (137, 'mov qword ptr [rsp + 0x50], r10'),
    (142, 'mov qword ptr [rsp + 0x58], r10'),
    (147, 'mov qword ptr [rsp + 0x60], r10'),
    (152, 'mov qword ptr [rsp + 0x68], r10'),
    (157, 'mov qword ptr [rsp + 0x70], r10'),
    (162, 'mov qword ptr [rsp + 0x78], r10'),
    (167, 'mov qword ptr [rsp + 0x80], r10'),
    (175, 'mov qword ptr [rsp + 0x88], r10'),
    (183, 'mov rdi, qword ptr [rsp + 0x10]'),
    (188, 'mov r8, qword ptr [rsp + 0x38]'),
    (193, 'add rdi, r8'),
    (196, 'and rdi, -0x8'),
    (200, 'and r8, 0x7'),
    (204, 'mov qword ptr [rsp + 0x90], r8'),
    (212, 'mov r9, qword ptr [rsp + 0x40]'),
    (217, 'mov qword ptr [rsp + 0x98], r9'),
    (225, 'lea rsi, [rsp + 0x90]'),
    (233, 'call', -36240),
    (238, 'mov r8, qword ptr [rsp + 0x90]'),
    (246, 'cmp r8, 0x0'),
    (250, 'je', 436),
    (256, 'cmp r8, 0x1'),
    (260, 'jne', 994),
    (266, 'mov r8, qword ptr [rsp + 0x38]'),
    (271, 'mov r9, qword ptr [rsp + 0x40]'),
    (276, 'mov r10, qword ptr [rsp + 0xb8]'),
    (284, 'sub r9, r10'),
    (287, 'mov qword ptr [rsp + 0x40], r9'),
    (292, 'add r10, r8'),
    (295, 'mov qword ptr [rsp + 0x38], r10'),
    (300, 'mov r9, qword ptr [rsp + 0xa0]'),
    (308, 'cmp r9, 0x2'),
    (312, 'jne', 183),
    (318, 'mov r9, qword ptr [rsp + 0x98]'),
    (326, 'mov r10, qword ptr [rsp + 0xa8]'),
    (334, 'add r8, r10'),
    (337, 'mov r11, qword ptr [rsp + 0xb0]'),
    (345, 'cmp r9, 0x1'),
    (349, 'je', 388),
    (351, 'cmp r9, 0x2'),
    (355, 'je', 406),
    (357, 'cmp r9, 0x3'),
    (361, 'je', 421),
    (363, 'cmp r9, 0x4'),
    (367, 'jne', 183),
    (373, 'mov qword ptr [rsp + 0x68], r8'),
    (378, 'mov qword ptr [rsp + 0x70], r11'),
    (383, 'jmp', 183),
    (388, 'mov qword ptr [rsp + 0x78], r8'),
    (393, 'mov qword ptr [rsp + 0x80], r11'),
    (401, 'jmp', 183),
    (406, 'mov qword ptr [rsp + 0x48], r8'),
    (411, 'mov qword ptr [rsp + 0x50], r11'),
    (416, 'jmp', 183),
    (421, 'mov qword ptr [rsp + 0x58], r8'),
    (426, 'mov qword ptr [rsp + 0x60], r11'),
    (431, 'jmp', 183),
    (436, 'mov r9, qword ptr [rsp + 0x48]'),
    (441, 'cmp r9, 0x0'),
    (445, 'je', 994),
    (451, 'mov r10, qword ptr [rsp + 0x80]'),
    (459, 'cmp r10, 0x0'),
    (463, 'je', 994),
    (469, 'cmp r10, 0x101'),
    (476, 'jae', 994),
    (482, 'mov r8, qword ptr [rsp + 0x10]'),
    (487, 'mov r9, qword ptr [rsp + 0x78]'),
    (492, 'add r8, r9'),
    (495, 'lea r9, [rsp + 0xd0]'),
    (503, 'mov qword ptr [rsp + 0xc0], r10'),
    (511, 'movzx r11, byte ptr [r8]'),
    (515, 'mov byte ptr [r9], r11b'),
    (518, 'add r8, 0x1'),
    (522, 'add r9, 0x1'),
    (526, 'sub r10, 0x1'),
    (530, 'cmp r10, 0x0'),
    (534, 'jne', 511),
    (536, 'lea rdi, [rsp + 0xd0]'),
    (544, 'lea rsi, [rsp + 0xc0]'),
    (552, 'lea rdx, [rsp + 0xc8]'),
    (560, 'call', -122528),
    (565, 'mov rdi, qword ptr [rsp + 0x10]'),
    (570, 'lea rsi, [rsp + 0xc0]'),
    (578, 'lea rdx, [rsp + 0x1d0]'),
    (586, 'call', -74432),
    (591, 'mov r8, qword ptr [rsp + 0x1d0]'),
    (599, 'cmp r8, -0x1'),
    (603, 'je', 706),
    (605, 'mov rdi, qword ptr [rsp + 0x10]'),
    (610, 'mov rsi, qword ptr [rsp + 0x18]'),
    (615, 'mov r9, qword ptr [rsi]'),
    (618, 'mov r10, qword ptr [rdi + 0x548]'),
    (625, 'imul r9, r10'),
    (629, 'add r9, r8'),
    (632, 'shl r9, 0x6'),
    (636, 'mov r10, qword ptr [rdi + 0x550]'),
    (643, 'add r9, r10'),
    (646, 'add r9, rdi'),
    (649, 'mov r10, qword ptr [r9]'),
    (652, 'shr r10, 0x3'),
    (656, 'and r10, 0x3'),
    (660, 'mov qword ptr [rsp + 0x88], r10'),
    (668, 'mov r11, 0x1c8'),
    (675, 'imul r8, r11'),
    (679, 'mov r9, qword ptr [rdi + 0x540]'),
    (686, 'add r8, r9'),
    (689, 'add r8, rdi'),
    (692, 'mov r9, qword ptr [r8 + 0x8]'),
    (696, 'and r9, 0x4'),
    (700, 'cmp r9, 0x0'),
    (704, 'jne', 718),
    (706, 'mov r10, 0x0'),
    (713, 'mov qword ptr [rsp + 0x60], r10'),
    (718, 'mov r8, qword ptr [rsp + 0x70]'),
    (723, 'mov r9, qword ptr [rsp + 0x60]'),
    (728, 'or r8, r9'),
    (731, 'cmp r8, 0x0'),
    (735, 'je', 994),
    (741, 'mov rdi, qword ptr [rsp + 0x20]'),
    (746, 'mov r8, qword ptr [rdi + 0x8]'),
    (750, 'mov r9, qword ptr [rdi + 0x10]'),
    (754, 'add r8, r9'),
    (757, 'add r8, rdi'),
    (760, 'mov qword ptr [rsp + 0x1e8], r8'),
    (768, 'mov r8, qword ptr [rsp + 0x80]'),
    (776, 'add r8, 0x5f'),
    (780, 'and r8, -0x8'),
    (784, 'mov qword ptr [rsp + 0x1d8], r8'),
    (792, 'mov r10, 0x14'),
    (799, 'mov qword ptr [rsp + 0x1e0], r10'),
    (807, 'lea rsi, [rsp + 0x1d8]'),
    (815, 'call', -121296),
    (820, 'cmp rax, 0x0'),
    (824, 'jne', 1016),
    (830, 'mov r8, qword ptr [rsp + 0x1e8]'),
    (838, 'mov r10, qword ptr [rsp + 0x30]'),
    (843, 'mov qword ptr [r8 + 0x10], r10'),
    (847, 'mov r10, qword ptr [rsp + 0x88]'),
    (855, 'mov qword ptr [r8 + 0x18], r10'),
    (859, 'mov r10, qword ptr [rsp + 0x80]'),
    (867, 'mov qword ptr [r8 + 0x20], r10'),
    (871, 'mov r10, qword ptr [rsp + 0x48]'),
    (876, 'mov qword ptr [r8 + 0x28], r10'),
    (880, 'mov r10, qword ptr [rsp + 0x50]'),
    (885, 'mov qword ptr [r8 + 0x30], r10'),
    (889, 'mov r10, qword ptr [rsp + 0x70]'),
    (894, 'mov qword ptr [r8 + 0x40], r10'),
    (898, 'cmp r10, 0x0'),
    (902, 'je', 913),
    (904, 'mov r11, qword ptr [rsp + 0x68]'),
    (909, 'mov qword ptr [r8 + 0x38], r11'),
    (913, 'mov r10, qword ptr [rsp + 0x60]'),
    (918, 'mov qword ptr [r8 + 0x50], r10'),
    (922, 'cmp r10, 0x0'),
    (926, 'je', 937),
    (928, 'mov r11, qword ptr [rsp + 0x58]'),
    (933, 'mov qword ptr [r8 + 0x48], r11'),
    (937, 'mov r9, r8'),
    (940, 'add r9, 0x58'),
    (944, 'lea r8, [rsp + 0xd0]'),
    (952, 'mov r10, qword ptr [rsp + 0x80]'),
    (960, 'movzx r11, byte ptr [r8]'),
    (964, 'mov byte ptr [r9], r11b'),
    (967, 'add r8, 0x1'),
    (971, 'add r9, 0x1'),
    (975, 'sub r10, 0x1'),
    (979, 'cmp r10, 0x0'),
    (983, 'jne', 960),
    (985, 'mov r10, 0x1'),
    (992, 'jmp', 1001),
    (994, 'mov r10, 0x0'),
    (1001, 'mov rcx, qword ptr [rsp + 0x28]'),
    (1006, 'mov qword ptr [rcx], r10'),
    (1009, 'mov rax, 0x0'),
    (1016, 'add rsp, 0x1f8'),
    (1023, 'ret'),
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "rpc-partial-test.o":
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
    entry = vector_address(runner, system, nm, "_test_rpc_partial" if system == "macos" else "test_rpc_partial")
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
