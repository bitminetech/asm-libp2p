#!/usr/bin/env python3
"""Check the linked stream abort, all incoming requests and the extension and subscription callees."""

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
ENTRY = "libp2p_stream_abort"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 41, "x86_64": 43, "riscv64": 41}
CALLEES = {
    "reset": ("libp2p_stream_reset", {
        "arm64": (152, 176), "x86_64": (148, 160), "riscv64": (148, 176),
    }),
}
PATHS = {
    "arm64": {
        "libp2p_stream_ms": [
            (1264, "cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2 handle d28000a3 f9003be3 aa1b03e0 910183e1 f9400782", "a94573fb"),
        ],
        "libp2p_stream_data": [
            (596, "cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2 handle d28000a3 f9003be3 aa1b03e0 910183e1 f9400782", "a94573fb"),
        ],
        "libp2p_gossip_rx": [
            (616, "cb1b0263 f90033e3 aa1b03e0 910183e1 9101a3e2 handle d28000a3 f9003be3 aa1b03e0 910183e1 f9400782", "a94573fb"),
        ],
        "libp2p_on_stream_write": [
            (132, "d2800083 f90027e3 f9400be0 9100e3e1 f94013e2", "d2800000"),
        ],
        "libp2p_q_opened": [(168, 'f9401be4 b4000624 f9400be0 8b000084 f9400883 b50005a3 f9400485 d280d206 9b067ca5 f9428804 8b050084 8b000084 f9400485 927600a5 b4000485 f9434085 f9400fe1 f9400c26 eb0600bf 540003e1 f94017e4 b50004a4 d2800083 f90023e3 9100c3e1 f94013e2', '14000022')],
    },
    "x86_64": {
        "libp2p_stream_ms": [
            (1556, "4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428 handle 48c744243005000000 4c89ff 488d742420 498b5608", "4881c4e8000000"),
        ],
        "libp2p_stream_data": [
            (637, "4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428 handle 48c744243005000000 4c89ff 488d742420 498b5608", "4881c4c8000000"),
        ],
        "libp2p_gossip_rx": [
            (780, "4889d8 4c29f8 4889442420 4c89ff 488d742420 488d542428 handle 48c744243005000000 4c89ff 488d742420 498b5608", "4881c4c8000000"),
        ],
        "libp2p_on_stream_write": [
            (149, "741c 48c744243804000000 488b3c24 488d742428 488b542410", "31c0"),
        ],
        "libp2p_q_opened": [(217, '4c8b442440 4d85c0 0f84ef000000 488b7c2420 4901f8 498b4810 4885c9 0f85da000000 4d8b4808 49c7c290060000 4d0fafca 4c8b8710050000 4d01c8 4901f8 4d8b4808 4981e100040000 4d85c9 0f84aa000000 4d8b8880060000 488b742428 4c8b5618 4d39d1 0f8591000000 4c8b442438 4d85c0 0f85a8000000 48c7c104000000 48894c2450 488d742440 488b542430', 'e997000000')],
    },
    "riscv64": {
        "libp2p_stream_ms": [
            (488, "419482b3 f896 8566 188c 18b0 handle 4295 e116 8566 188c 008d3603", "ac3d"),
            (1062, "419482b3 f896 8566 188c 18b0 handle 4295 e116 8566 188c 008d3603", "6082"),
        ],
        "libp2p_stream_data": [
            (400, "419482b3 f896 8566 188c 18b0 handle 4295 e116 8566 188c 008d3603", "6082"),
        ],
        "libp2p_gossip_rx": [
            (430, "419482b3 f896 8566 188c 18b0 handle 4295 e116 8566 188c 008d3603", "6082"),
        ],
        "libp2p_on_stream_write": [
            (136, "00400693 04d13423 01013503 03810593 02013603", "00000513"),
        ],
        "libp2p_q_opened": [(164, '03013703 0c070063 01013503 00a70733 01073683 0a069863 00873783 69000813 030787b3 51053703 00f70733 00a70733 00873783 4007f793 08078663 68073783 01813583 0185b803 07079e63 02813703 08071a63 00400693 04d13023 03010593 02013603', '0880006f')],
    },
}


def caller_edge(runner, target, isa, leaf, length, nm, listing, objdump):
    positions = {address: i for i, (address, _, _) in enumerate(listing)}
    expected = {}
    for caller, paths in PATHS[isa].items():
        origin = linked_address(runner, target, 1, nm, caller)
        for offset, setup, after in paths:
            pc = origin + offset
            at = positions[pc]
            pattern = setup.split()
            actual = listing[at-len(pattern):at]
            if caller not in ("libp2p_on_stream_write", "libp2p_q_opened"):
                pc0, code, _ = actual[pattern.index("handle")]
                encoded = bytes.fromhex(code)
                if isa != "x86_64":
                    encoded = encoded[::-1]
                if call_target(isa, pc0, encoded) != linked_address(runner, target, 1, nm, "libp2p_stream_handle"):
                    raise ValueError(f"{runner}: missing handle construction at {caller}+{offset}")
                pattern[pattern.index("handle")] = code
            if [row[1] for row in actual] != pattern or listing[at+1][1] != after:
                raise ValueError(f"{runner}: changed argument or continuation at {caller}+{offset}")
            expected[pc] = dict(caller=caller, offset=offset)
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
        edges.append(expected.pop(address))
    if expected:
        raise ValueError(f"{runner}: missing the original calls to {ENTRY}")
    return edges


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-abort-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_abort" if system == "macos" else "test_stream_abort")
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
        offset, distance = axes[isa]
        site = start + offset
        encoded = text_bytes(runner, site, 5 if isa == "x86_64" else 4, objdump)
        if callee != start + distance or call_target(isa, site, encoded) != callee:
            raise ValueError(f"{runner}: stream abort must call {name} at the bound address")
        if text_bytes(runner, callee, len(model), objdump) != model:
            raise ValueError(f"{runner}: {name} image mismatch")
        results[name] = dict(address=callee, call=site, image_sha256=hashlib.sha256(model).hexdigest())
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
    if set(images) != set(PATHS) | {key + "-" + axis for key in CALLEES for axis in PATHS}:
        raise ValueError("expected stream abort and callee images for each ISA")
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
        "calls": caller_edge(runner, args.target, isa, leaf, len(image), args.nm, listing, args.objdump),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
