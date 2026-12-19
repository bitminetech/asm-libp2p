#!/usr/bin/env python3
"""Check the linked CheckEvent, its full call tree and caller setup."""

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
ENTRY = "libp2p_check_event"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

ADDRESS = runpy.run_path(str(ROOT / "verification/check-addr/check-linked.py"))
LENGTHS = {"arm64": 314, "x86_64": 323, "riscv64": 287}
CALLEES = {
    "arm64": [(ENTRY, "check_addr", "libp2p_check_addr", 1244, 1264)],
    "x86_64": [(ENTRY, "check_addr", "libp2p_check_addr", 1367, 1392)],
    "riscv64": [(ENTRY, "check_addr", "libp2p_check_addr", 1132, 1152)],
}

X86_DECODE = (
    (0, "sub rsp, 0x8"),
    (4, "mov rax, qword ptr [rsi]"),
    (7, "cmp rax, 0x10"),
    (11, "jb", 1349),
    (17, "mov rcx, qword ptr [rdi]"),
    (20, "cmp rax, rcx"),
    (23, "jb", 1349),
    (29, "cmp rcx, 0x18"),
    (33, "jb", 1349),
    (39, "mov rax, rcx"),
    (42, "and rax, 0x7"),
    (46, "cmp rax, 0x0"),
    (50, "jne", 1349),
    (56, "mov r8, qword ptr [rdi + 0x8]"),
    (60, "cmp r8, 0x1"),
    (64, "jne", 81),
    (66, "cmp rcx, 0x38"),
    (70, "jb", 1349),
    (76, "jmp", 1363),
    (81, "cmp r8, 0x2"),
    (85, "jne", 92),
    (87, "jmp", 1356),
    (92, "cmp r8, 0x3"),
    (96, "jne", 113),
    (98, "cmp rcx, 0x20"),
    (102, "jb", 1349),
    (108, "jmp", 1356),
    (113, "cmp r8, 0x4"),
    (117, "jne", 166),
    (119, "cmp rcx, 0x20"),
    (123, "jb", 1349),
    (129, "mov rax, qword ptr [rdi + 0x18]"),
    (133, "cmp rax, 0x10001"),
    (139, "jae", 1349),
    (145, "mov r9, rcx"),
    (148, "sub r9, 0x20"),
    (152, "cmp r9, rax"),
    (155, "jb", 1349),
    (161, "jmp", 1356),
    (166, "cmp r8, 0x5"),
    (170, "jne", 187),
    (172, "cmp rcx, 0x20"),
    (176, "jb", 1349),
    (182, "jmp", 1356),
    (187, "cmp r8, 0x6"),
    (191, "jne", 208),
    (193, "cmp rcx, 0x20"),
    (197, "jb", 1349),
    (203, "jmp", 1356),
    (208, "cmp r8, 0x7"),
    (212, "jne", 283),
    (214, "cmp rcx, 0x80"),
    (221, "jb", 1349),
    (227, "mov rax, qword ptr [rdi + 0x38]"),
    (231, "cmp rax, 0x31"),
    (235, "jae", 1349),
    (241, "mov rax, qword ptr [rdi + 0x70]"),
    (245, "cmp rax, 0x2"),
    (249, "jae", 1349),
    (255, "cmp rax, 0x0"),
    (259, "je", 278),
    (261, "mov rax, qword ptr [rdx + 0x5f0]"),
    (268, "cmp rax, 0x0"),
    (272, "je", 1349),
    (278, "jmp", 1363),
    (283, "cmp r8, 0x8"),
    (287, "jne", 294),
    (289, "jmp", 1356),
    (294, "cmp r8, 0x9"),
    (298, "jne", 454),
    (304, "cmp rcx, 0x28"),
    (308, "jb", 1349),
    (314, "mov rax, qword ptr [rdi + 0x20]"),
    (318, "cmp rax, 0x1"),
    (322, "jb", 1349),
    (328, "cmp rax, 0x5"),
    (332, "jae", 1349),
    (338, "mov r10, rdi"),
    (341, "add r10, 0x28"),
    (345, "mov r9, rcx"),
    (348, "sub r9, 0x28"),
    (352, "cmp r9, 0x88"),
    (359, "jb", 1349),
    (365, "mov r8, qword ptr [r10]"),
    (368, "cmp r8, 0x1"),
    (372, "jb", 1349),
    (378, "cmp r8, 0x81"),
    (385, "jae", 1349),
    (391, "mov rsi, r10"),
    (394, "add rsi, 0x8"),
    (398, "movzx edx, byte ptr [rsi]"),
    (401, "cmp rdx, 0xa"),
    (405, "je", 1349),
    (411, "add rsi, 0x1"),
    (415, "sub r8, 0x1"),
    (419, "cmp r8, 0x0"),
    (423, "jne", 398),
    (425, "add r10, 0x88"),
    (432, "sub r9, 0x88"),
    (439, "sub rax, 0x1"),
    (443, "cmp rax, 0x0"),
    (447, "jne", 352),
    (449, "jmp", 1356),
    (454, "cmp r8, 0xa"),
    (458, "jne", 495),
    (460, "cmp rcx, 0x20"),
    (464, "jb", 1349),
    (470, "mov rax, qword ptr [rdi + 0x18]"),
    (474, "mov r9, rcx"),
    (477, "sub r9, 0x20"),
    (481, "cmp r9, rax"),
    (484, "jb", 1349),
    (490, "jmp", 1356),
    (495, "cmp r8, 0xb"),
    (499, "jne", 506),
    (501, "jmp", 1356),
    (506, "cmp r8, 0xc"),
    (510, "jne", 517),
    (512, "jmp", 1356),
    (517, "cmp r8, 0xd"),
    (521, "jne", 570),
    (523, "mov rax, qword ptr [rdi + 0x10]"),
    (527, "cmp rax, 0x1"),
    (531, "jb", 1349),
    (537, "cmp rax, 0x101"),
    (543, "jae", 1349),
    (549, "mov r9, rcx"),
    (552, "sub r9, 0x18"),
    (556, "cmp r9, rax"),
    (559, "jb", 1349),
    (565, "jmp", 1356),
    (570, "cmp r8, 0xe"),
    (574, "jne", 623),
    (576, "mov rax, qword ptr [rdi + 0x10]"),
    (580, "cmp rax, 0x1"),
    (584, "jb", 1349),
    (590, "cmp rax, 0x101"),
    (596, "jae", 1349),
    (602, "mov r9, rcx"),
    (605, "sub r9, 0x18"),
    (609, "cmp r9, rax"),
    (612, "jb", 1349),
    (618, "jmp", 1356),
    (623, "cmp r8, 0xf"),
    (627, "jne", 746),
    (629, "cmp rcx, 0x48"),
    (633, "jb", 1349),
    (639, "mov rax, qword ptr [rdi + 0x10]"),
    (643, "cmp rax, 0x1"),
    (647, "jb", 1349),
    (653, "cmp rax, 0x21"),
    (657, "jae", 1349),
    (663, "mov rax, qword ptr [rdi + 0x38]"),
    (667, "cmp rax, 0x1"),
    (671, "jb", 1349),
    (677, "cmp rax, 0x101"),
    (683, "jae", 1349),
    (689, "mov r9, rcx"),
    (692, "sub r9, 0x48"),
    (696, "cmp r9, rax"),
    (699, "jb", 1349),
    (705, "sub r9, rax"),
    (708, "and r9, -0x8"),
    (712, "mov r10, qword ptr [rdx + 0x2b8]"),
    (719, "mov rax, qword ptr [rdi + 0x40]"),
    (723, "cmp r10, rax"),
    (726, "jb", 1349),
    (732, "cmp r9, rax"),
    (735, "jb", 1349),
    (741, "jmp", 1356),
    (746, "cmp r8, 0x10"),
    (750, "jne", 791),
    (752, "cmp rcx, 0x40"),
    (756, "jb", 1349),
    (762, "mov rax, qword ptr [rdi + 0x18]"),
    (766, "cmp rax, 0x1"),
    (770, "jb", 1349),
    (776, "cmp rax, 0x21"),
    (780, "jae", 1349),
    (786, "jmp", 1356),
    (791, "cmp r8, 0x11"),
    (795, "jne", 836),
    (797, "cmp rcx, 0x20"),
    (801, "jb", 1349),
    (807, "mov rax, qword ptr [rdi + 0x18]"),
    (811, "cmp rax, 0x1"),
    (815, "jb", 1349),
    (821, "cmp rax, 0x4"),
    (825, "jae", 1349),
    (831, "jmp", 1356),
    (836, "cmp r8, 0x12"),
    (840, "jne", 857),
    (842, "cmp rcx, 0x20"),
    (846, "jb", 1349),
    (852, "jmp", 1356),
    (857, "cmp r8, 0x13"),
    (861, "jne", 926),
    (863, "cmp rcx, 0xa0"),
    (870, "jb", 1349),
    (876, "mov rax, qword ptr [rdi + 0x10]"),
    (880, "cmp rax, 0x1"),
    (884, "jb", 1349),
    (890, "cmp rax, 0x101"),
    (896, "jae", 1349),
    (902, "mov r9, rcx"),
    (905, "sub r9, 0xa0"),
    (912, "cmp r9, rax"),
    (915, "jb", 1349),
    (921, "jmp", 1356),
    (926, "cmp r8, 0x14"),
    (930, "jne", 1026),
    (932, "cmp rcx, 0x20"),
    (936, "jb", 1349),
    (942, "mov rax, qword ptr [rdi + 0x10]"),
    (946, "cmp rax, 0x4"),
    (950, "jae", 1349),
    (956, "cmp rax, 0x0"),
    (960, "je", 979),
    (962, "mov rax, qword ptr [rdx + 0x4c0]"),
    (969, "cmp rax, 0x0"),
    (973, "je", 1349),
    (979, "mov rax, qword ptr [rdi + 0x18]"),
    (983, "cmp rax, 0x1"),
    (987, "jb", 1349),
    (993, "cmp rax, 0x101"),
    (999, "jae", 1349),
    (1005, "mov r9, rcx"),
    (1008, "sub r9, 0x20"),
    (1012, "cmp r9, rax"),
    (1015, "jb", 1349),
    (1021, "jmp", 1356),
    (1026, "cmp r8, 0x15"),
    (1030, "jne", 1079),
    (1032, "mov rax, qword ptr [rdi + 0x10]"),
    (1036, "cmp rax, 0x1"),
    (1040, "jb", 1349),
    (1046, "cmp rax, 0x101"),
    (1052, "jae", 1349),
    (1058, "mov r9, rcx"),
    (1061, "sub r9, 0x18"),
    (1065, "cmp r9, rax"),
    (1068, "jb", 1349),
    (1074, "jmp", 1356),
    (1079, "cmp r8, 0x16"),
    (1083, "jne", 1229),
    (1089, "cmp rcx, 0x38"),
    (1093, "jb", 1349),
    (1099, "mov rax, qword ptr [rdi + 0x18]"),
    (1103, "cmp rax, 0x1"),
    (1107, "jb", 1349),
    (1113, "cmp rax, 0x101"),
    (1119, "jae", 1349),
    (1125, "mov r9, rcx"),
    (1128, "sub r9, 0x38"),
    (1132, "cmp r9, rax"),
    (1135, "jb", 1349),
    (1141, "mov r10, qword ptr [rdx + 0x2b0]"),
    (1148, "sub r9, rax"),
    (1151, "and r9, -0x8"),
    (1155, "mov rax, qword ptr [rdi + 0x20]"),
    (1159, "cmp r10, rax"),
    (1162, "jb", 1349),
    (1168, "cmp r9, rax"),
    (1171, "jb", 1349),
    (1177, "sub r9, rax"),
    (1180, "and r9, -0x8"),
    (1184, "mov rax, qword ptr [rdi + 0x28]"),
    (1188, "cmp r10, rax"),
    (1191, "jb", 1349),
    (1197, "cmp r9, rax"),
    (1200, "jb", 1349),
    (1206, "sub r9, rax"),
    (1209, "and r9, -0x8"),
    (1213, "mov rax, qword ptr [rdi + 0x30]"),
    (1217, "cmp r10, rax"),
    (1220, "jb", 1349),
    (1222, "cmp r9, rax"),
    (1225, "jb", 1349),
    (1227, "jmp", 1356),
    (1229, "cmp r8, 0x17"),
    (1233, "jne", 1289),
    (1235, "cmp rcx, 0x28"),
    (1239, "jb", 1349),
    (1241, "mov rax, qword ptr [rdi + 0x18]"),
    (1245, "cmp rax, 0x1"),
    (1249, "jb", 1349),
    (1251, "cmp rax, 0x3"),
    (1255, "jae", 1349),
    (1257, "mov rax, qword ptr [rdi + 0x20]"),
    (1261, "cmp rax, 0x1"),
    (1265, "jb", 1349),
    (1267, "cmp rax, 0x101"),
    (1273, "jae", 1349),
    (1275, "mov r9, rcx"),
    (1278, "sub r9, 0x28"),
    (1282, "cmp r9, rax"),
    (1285, "jb", 1349),
    (1287, "jmp", 1356),
    (1289, "cmp r8, 0x18"),
    (1293, "jne", 1349),
    (1295, "cmp rcx, 0x40"),
    (1299, "jb", 1349),
    (1301, "mov rax, qword ptr [rdx + 0x5f0]"),
    (1308, "cmp rax, 0x0"),
    (1312, "je", 1349),
    (1314, "cmp rcx, 0x10041"),
    (1321, "jae", 1349),
    (1323, "mov rax, qword ptr [rdi + 0x38]"),
    (1327, "cmp rax, 0x10000"),
    (1333, "jae", 1349),
    (1335, "mov r9, rcx"),
    (1338, "sub r9, 0x40"),
    (1342, "cmp r9, rax"),
    (1345, "jb", 1349),
    (1347, "jmp", 1363),
    (1349, "mov eax, 0x2"),
    (1354, "jmp", 1372),
    (1356, "mov eax, 0x0"),
    (1361, "jmp", 1372),
    (1363, "add rdi, 0x18"),
    (1367, "call", 1392),
    (1372, "add rsp, 0x8"),
    (1376, "ret"),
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
            if op.replace("0xfffffffffffffff8", "-0x8").removesuffix("q") != mnemonic:
                raise ValueError(f"unexpected operands at {off:#x}: {op}")


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    public = "_libp2p_step" if target.startswith("macos-") else "libp2p_step"
    base = linked_address(runner, target, 4, nm, public)
    child = linked_address(runner, target, 4, nm, "libp2p_check_addr")
    size = {"arm64": 40, "x86_64": 30, "riscv64": 22}[isa]
    routes = ADDRESS["check_caller"](runner, target, isa, child, size, nm, listing)
    site = base + ADDRESS["PUBLIC_STATUS"][isa][0]
    for pc, _, op in listing:
        branch = BRANCH.match(op)
        if not branch or leaf <= pc < leaf + length:
            continue
        destination = int(branch[2], 16)
        if leaf <= destination < leaf + length:
            if pc != site or destination != leaf or branch[1] not in CALL_OPS:
                raise ValueError(f"{runner}: unexpected entry edge at {pc:#x}")
    call = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
    if call_target(isa, site, call) != leaf:
        raise ValueError(f"{runner}: step must call CheckEvent")
    return {"step": site, "address_paths": routes}


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "check-event-test.o":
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
    entry = vector_address(runner, system, nm, "_test_check_event" if system == "macos" else "test_check_event")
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

    origins = {ENTRY: address(ENTRY, len(model["event"]))}
    results = {}
    for parent, key, name, offset, distance in CALLEES[isa]:
        image = bytes(model[key])
        child = address(name, len(image))
        site = origins[parent] + offset
        call = text_bytes(runner, site, 5 if isa == "x86_64" else 4, args.objdump)
        if child != origins[parent] + distance or call_target(isa, site, call) != child:
            raise ValueError(f"{runner}: {parent}+{offset} must call {name}")
        if text_bytes(runner, child, len(image), args.objdump) != image:
            raise ValueError(f"{runner}: {name} image mismatch")
        results[name] = dict(address=child, call=site, image_sha256=hashlib.sha256(image).hexdigest())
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
        raise ValueError("missing event model")
    image = bytes(images[isa]["event"])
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
