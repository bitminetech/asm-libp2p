#!/usr/bin/env python3
"""Bind the reviewed leaf and the proposal comparison call to the linked images."""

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
ENTRY = "libp2p_stream_is_proposal"
BRANCH = re.compile(r"^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)")
CALL_OPS = {"call", "callq", "bl", "jal"}

LENGTHS = {"arm64": 26, "x86_64": 22, "riscv64": 23}
DISPATCH = "libp2p_stream_ms"

# Preserve the caller frame, stream register, explicit inputs, output slot and boolean test.
PROLOGUE = {
    "arm64": "a9ae7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb aa0003f3 f9400e74",
    "x86_64": "53 55 4154 4155 4156 4157 4881ece8000000 4889fb 488b6b18",
    "riscv64": "7169 e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee 84aa 0184b903",
}
# The selection test, Gossipsub input setup, both branches and common comparison.
CALLS = {
    "arm64": (164, "f9409269 b5000129 91082360 9104c261 9101a3e2",
        "d28001c9 f90033e9 910183e0 14000005 f9409a6a d280110b 9b0b2549 8b090360 91022261 9101e3e2", 208, "f9403fe0 b40007e0"),
    "x86_64": (202, "488b8320010000 4885c0 7528 498dbf08020000 488db330010000 488d542430",
        "48c74424280e000000 488d7c2428 eb12 48698b3001000088000000 4801c8 498d3c07 488db388000000 488d542440", 253, "488b442440 4885c0 0f8432010000"),
    "riscv64": (146, "1204b283 00029d63 208c8513 13048593 18b0",
        "42b9 f896 1888 a811 1304b303 08800393 02730333 929a 005c8533 08848593 0130", 182, "652a c571"),
}


def caller_edge(runner, target, isa, leaf, length, nm, listing):
    indices = {address: index for index, (address, _, _) in enumerate(listing)}
    caller = linked_address(runner, target, 1, nm, DISPATCH)
    gs_offset, select, setup, offset, after = CALLS[isa]
    choice = indices[caller + gs_offset]
    slot = select.split()
    if [row[1] for row in listing[choice - len(slot):choice]] != slot:
        raise ValueError(f"{runner}: changed Gossipsub selection or arguments")
    address, bits, op = listing[choice]
    target_addr = linked_address(runner, target, 1, nm, "libp2p_gs_proposal")
    encoded = bytes.fromhex(bits)
    if (op.split()[0] not in CALL_OPS or call_target(isa, address,
            encoded if isa == "x86_64" else encoded[::-1]) != target_addr):
        raise ValueError(f"{runner}: unexpected proposal source")
    prefix, args, suffix = PROLOGUE[isa].split(), setup.split(), after.split()
    start, site = indices[caller], indices[caller + offset]
    expected = {caller + offset}
    if (choice + 1 + len(args) != site
            or [raw for _, raw, _ in listing[start:start + len(prefix)]] != prefix
            or [raw for _, raw, _ in listing[site - len(args):site]] != args
            or [raw for _, raw, _ in listing[site + 1:site + 1 + len(suffix)]] != suffix):
        raise ValueError(f"{runner}: changed proposal comparison call or boolean consumption")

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
        expected.remove(address)
        edges.append({"caller": DISPATCH, "offset": offset,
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
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "stream-is-proposal-test.o":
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
    entry = vector_address(runner, system, nm, "_test_stream_is_proposal" if system == "macos" else "test_stream_is_proposal")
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
    if len(decoded) != LENGTHS[isa]:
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
