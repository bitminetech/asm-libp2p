#!/usr/bin/env python3
"""Check the linked stream termination insertion, its callers and all callee images."""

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
ENTRY = "libp2p_stream_kill"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 45, "x86_64": 46, "riscv64": 44}
CALLEES = {
    "stream_free": ("libp2p_stream_free", {
        "arm64": ([168], -272),
        "x86_64": ([164], -288),
        "riscv64": ([160], -304),
    }),
    "stream_reset": ("libp2p_stream_reset", {
        "arm64": ([-272 + 16], -272 - 68208),
        "x86_64": ([-288 + 13], -288 - 73904),
        "riscv64": ([-304 + 16], -304 - 53568),
    }),
    "heap_free": ("libp2p_heap_free", {
        "arm64": ([-272 + 32, -272 + 48, -272 - 68208 + 56], -272 - 103680),
        "x86_64": ([-288 + 31, -288 + 49, -288 - 73904 + 45], -288 - 110304),
        "riscv64": ([-304 + 32, -304 + 48, -304 - 53568 + 56], -304 - 79312),
    }),
}

# Frame, stream selection, snapshot, handle, reason and action-buffer setup.
CALLS = {
    "arm64": (
        ("libp2p_mux_end_frame", "a9bf7bfd 910003fd", 72,
         "f9405823 8b030003 92800004 f902dc64 f9405c24 b4000184 f942e464 37180124 36100124 f9400023 8b030000 "
         "91028023 91000041 91000062 97ffba94 14000002",
         "d2800000 a8c17bfd d65f03c0"),
        ("libp2p_q_reset", "a9bf7bfd", 128,
         "a9bf7bfd 910003fd f9429403 f9405c24 eb03009f 54000382 f9406024 eb03009f 54000322 f9406424 b40002e4 "
         "f9406824 f9405825 eb05009f 54000261 f942f006 8b060006 f94000c7 f94008c8 cb0800e7 f100e0ff 54000163 "
         "8b0800c9 91006129 91008108 f90008c8 d280040a f900012a d28000ca f900052a f9000925 f9000d3f",
         "d2800000 a8c17bfd d65f03c0"),
        ("libp2p_conn_teardown", "a9b17bfd 910003fd f9000be0 f9000fe2 f9400063 f90013e3 f9400024 f90017e4 f9400424 f9001be4", 352,
         "f9400be0 f9401be4 8b000084 f942f883 b100047f 54000960 f9002fe3 f9429005 d2802e06 9b067c63 8b050063 f90023e3 8b000063 f9409c66 f90027e6 f9409066 f9002be6 f9401be6 f90033e6 9117c0c6 f90037e6 f942fc86 f9005be6 f9430486 f9005fe6 f942dc86 f90063e6 f9400c66 f90043e6 f9403066 f90047e6 f9403466 f9004be6 f9400066 d3607cc6 f9402fe7 aa0600e7 f90073e7 d360fcc6 f9004fe6 d28000e6 f90077e6 92800006 f90057e6 f9403867 f90053e7 d2800006 f9003be6 b10004ff 540000c0 d2802e06 9b067ce7 8b0500e7 9101e0e7 f9003be7 d2800006 f9003fe6 f9401066 d10004c6 f10008df 54000202 f9401c66 b10004df 540001a0 d2801707 9b077cc6 f9429807 8b0700c6 f9003fe6 8b0000c6 f94028c7 f90067e7 f9402cc7 f9006be7 f94024c7 f9006fe7 910103e1 f9400fe2",
         "17ffffb1 f9400883"),
    ),
    "x86_64": (
        ("libp2p_mux_end_frame", "4883ec08 4c8b86b0000000", 95,
         "4901f8 49c7c1ffffffff 4d8988b8050000 4c8b8eb8000000 4983f900 743b 4d8b88c8050000 49f7c108000000 7526 "
         "49f7c104000000 7422 4c8b06 4c01c7 4989f0 4981c0a0000000 4889d6 4c89c2 e833d2feff eb05",
         "31c0 4883c408 c3"),
        ("libp2p_q_reset", "4883ec08", 137,
         "4883ec08 4c8b8728050000 4c8b8eb8000000 4d39c1 7377 4c8b8ec0000000 4d39c1 736b 4c8b8ec8000000 4d85c9 745f "
         "4c8b8ed0000000 4c8b96b0000000 4d39d1 754c 4c8b8fe0050000 4901f9 4d8b19 498b4910 4929cb 4983fb38 722d "
         "4d89c8 4901c8 4983c018 4883c120 49894910 b820000000 498900 b806000000 49894008 4d895010 31c0 49894018",
         "31c0 4883c408 c3"),
        ("libp2p_conn_teardown", "4881ecf8000000 48897c2410 4889542418 488b09 48894c2420 4c8b06 4c89442428 4c8b4608 4c89442430", 462,
         "488b7c2410 4c8b442430 4901f8 498b88f0050000 4883f9ff 0f8490010000 48894c2458 4c8b8f20050000 49c7c270010000 490fafca 4c01c9 48894c2440 4801f9 4c8b9138010000 4c89542448 4c8b9120010000 4c89542450 4c8b542430 4c89542460 4981c2f0050000 4c89542468 4d8b90f8050000 4c899424b0000000 4d8b9008060000 4c899424b8000000 4d8b90b8050000 4c899424c0000000 4c8b5118 4c89942480000000 4c8b5160 4c89942488000000 4c8b5168 4c89942490000000 4c8b11 49c1e220 4c8b5c2458 4d09d3 4c899c24e0000000 49c1ea20 4c89942498000000 49c7c207000000 4c899424e8000000 49c7c2ffffffff 4c899424a8000000 4c8b5970 4c899c24a0000000 49c7c200000000 4c89542470 4983fbff 7417 49c7c270010000 4d0fafda 4d01cb 4983c378 4c895c2470 49c7c200000000 4c89542478 4c8b5120 4983ea01 4983fa02 734b 4c8b5138 4983faff 7441 49c7c3b8000000 4d0fafd3 4c8b9f30050000 4d01da 4c89542478 4901fa 4d8b5a50 4c899c24c8000000 4d8b5a58 4c899c24d0000000 4d8b5a48 4c899c24d8000000 488d742440 488b542418",
         "e952feffff 498b4810"),
    ),
    "riscv64": (
        ("libp2p_mux_end_frame", "ff010113 00113023", 80,
         "0b05b683 00d506b3 fff00713 5ae6bc23 0b85b703 02070c63 5c86b703 00877793 02079463 00477793 02078263 "
         "0005b683 00d50533 0a058693 00060593 00068613 bc8f20ef 0080006f",
         "00000513 00013083 01010113 00008067"),
        ("libp2p_q_reset", "ff010113", 116,
         "ff010113 00113023 52853683 0b85b703 06d77463 0c05b703 06d77063 0c85b703 04070c63 0d05b703 0b05b783 "
         "04f71663 5e053803 01050833 00083883 01083283 405888b3 03800313 0268e663 005803b3 01838393 02028293 "
         "00583823 02000e13 01c3b023 00600e13 01c3b423 00f3b823 0003bc23",
         "00000513 00013083 01010113 00008067"),
        ("libp2p_conn_teardown", "f1010113 00113423 00a13823 00c13c23 0006b683 02d13023 0005b703 02e13423 0085b703 02e13823", 352,
         "01013503 03013703 00a70733 5f073683 fff00293 12568663 04d13c23 52053783 17000813 030686b3 00f686b3 04d13023 00a686b3 1386b803 05013423 1206b803 05013823 03013803 07013023 5f080813 07013423 5f873803 0b013823 60873803 0b013c23 5b873803 0d013023 0186b803 09013023 0606b803 09013423 0686b803 09013823 0006b803 02081813 05813883 0108e8b3 0f113023 02085813 09013c23 00700813 0f013423 fff00813 0b013423 0706b883 0b113023 00000813 07013823 fff00293 00588c63 17000813 030888b3 00f888b3 07888893 07113823 00000813 07013c23 0206b803 fff80813 00200293 04587063 0386b803 fff00293 02580a63 0b800893 03180833 53053883 01180833 07013c23 00a80833 05083883 0d113423 05883883 0d113823 04883883 0d113c23 04010593 01813603",
         "ec5ff06f 01073683"),
    ),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    expected = {}
    for symbol, frame, offset, setup, after in CALLS[isa]:
        caller = linked_address(runner, target, 1, nm, symbol)
        prefix, args, suffix = frame.split(), setup.split(), after.split()
        start, site = indices[caller], indices[caller + offset]
        expected[caller + offset] = (symbol, offset, setup, after)
        if ([raw for _, raw, _ in listing[start:start + len(prefix)]] != prefix
                or [raw for _, raw, _ in listing[site - len(args):site]] != args
                or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
            raise ValueError(f"{runner}: changed stream termination request or continuation in {symbol}")

    edges = []
    for index, (address, encoding, operation) in enumerate(listing):
        if leaf <= address < leaf + length:
            continue
        branch = BRANCH.match(operation)
        if not branch or not leaf <= int(branch[2], 16) < leaf + length:
            continue
        if int(branch[2], 16) != leaf or branch[1] not in CALL_OPS or address not in expected:
            raise ValueError(f"{runner}: unexpected branch into {ENTRY} at {address:#x}")
        size = 5 if isa == "x86_64" else 4
        encoded = bytes.fromhex(encoding)
        encoded = encoded if isa == "x86_64" else encoded[::-1]
        if len(encoded) != size or call_target(isa, address, encoded) != leaf:
            raise ValueError(f"{runner}: encoded call at {address:#x} does not reach {ENTRY}")
        symbol, offset, setup, after = expected.pop(address)
        edges.append({"caller": symbol, "offset": offset,
                      "setup": setup, "result": after})
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-kill-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_kill" if system == "macos" else "test_stream_kill")
    if text_bytes(runner, leaf, len(model), objdump) != model:
        raise ValueError(f"{runner}: vector executable has different {ENTRY} bytes")
    instructions = disassembly(runner, objdump, isa, f"--start-address={entry:#x}",
                               f"--stop-address={entry + 8:#x}")
    branch = BRANCH.match(instructions[0][2]) if instructions and instructions[0][0] == entry else None
    if not branch or branch[1] not in {"b", "j", "jmp", "jmpq"} or int(branch[2], 16) != leaf:
        raise ValueError(f"{runner}: direct test must tail-branch to {ENTRY}")


def check_callees(runner, isa, start, resolve, objdump, models):
    results = {}
    for key, (name, axes) in CALLEES.items():
        model = bytes(models[key + "-" + isa])
        callee = resolve(name, len(model))
        offsets, distance = axes[isa]
        origin = start
        if callee != origin + distance:
            raise ValueError(f"{runner}: {name} moved from its bound address")
        sites = [origin + offset for offset in offsets]
        for site in sites:
            encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
            if call_target(isa, site, encoded) != callee:
                raise ValueError(f"{runner}: instruction at {site:#x} does not call {name}")
        if text_bytes(runner, callee, len(model), objdump) != model:
            raise ValueError(f"{runner}: {name} image mismatch")
        results[name] = dict(address=callee, calls=sites, image_sha256=hashlib.sha256(model).hexdigest())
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
    if set(images) != set(CALLS) | {key + "-" + axis for key in CALLEES for axis in CALLS}:
        raise ValueError("expected stream termination insertion and callee images for each ISA")
    image = bytes(images[isa])
    leaf = linked_address(runner, args.target, len(image), args.nm, ENTRY)
    if text_bytes(runner, leaf, len(image), args.objdump) != image:
        raise ValueError(f"{runner}: linked bytes disagree with {ENTRY}'s reviewed image")
    check_vector_entry(args.vectors_runner, system, isa, image, args.nm, args.objdump)
    callee = check_callees(runner, isa, leaf,
        lambda name, size: linked_address(runner, args.target, size, args.nm, name), args.objdump, images)
    vector = args.vectors_runner
    vector_callee = check_callees(vector, isa, vector_address(vector, system, args.nm, ENTRY),
        lambda name, size: vector_address(vector, system, args.nm, name), args.objdump, images)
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
        "callee": callee, "vector_callee": vector_callee,
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
