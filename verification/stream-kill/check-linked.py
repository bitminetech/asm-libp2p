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
        ("libp2p_mux_end_frame", "a9af7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 400,
         "aa1403e0 910183e1 cb1b0009 f9000029 f9409c0a f940900b a900ac2a f942936c cb0c0129 d28de9ca f2ba6f4a "
         "f2c0002a 9b0a7d29 d3459129 f9000c29 f9400409 f9428b6a d280d20b 9b0b2929 f9001029 8b09036a f942fd4b "
         "f943054d a907342b f942dd4b f900402b f940380a f9403c0b a9062c2a d2802e0d 9117c129 9b0d316e 9101c1ce "
         "b100057f 9a8e012e 9b0d314f 9101e1ef b100055f 9a8f03ef a902bc2e f9400c09 f940300a a9042829 f9403409 "
         "b940000a a9052829 f9001c3f f9401009 d1000529 f100053f 540001c8 f9401c09 b100053f 54000160 d280170a "
         "f9429b6b 9b0a2d29 f9001c29 8b090369 f940292a f9402d2b a908ac2a f9402529 f9004c29 aa1b03e0 f9402c29 "
         "f9400c2a aa098149 d28000ea a90a2829 f9400782",
         "1400000d f27e02bf 54000160 cb1b0283"),
        ("libp2p_q_reset", "a9af7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 368,
         "aa1403e0 910183e1 cb1b0009 f9000029 f9409c0a f940900b a900ac2a f942936c cb0c0129 d28de9ca f2ba6f4a "
         "f2c0002a 9b0a7d29 d3459129 f9000c29 f9400409 f9428b6a d280d20b 9b0b2929 f9001029 8b09036a f942fd4b "
         "f943054d a907342b f942dd4b f900402b f940380a f9403c0b a9062c2a d2802e0d 9117c129 9b0d316e 9101c1ce "
         "b100057f 9a8e012e 9b0d314f 9101e1ef b100055f 9a8f03ef a902bc2e f9400c09 f940300a a9042829 f9403409 "
         "b940000a a9052829 f9001c3f f9401009 d1000529 f100053f 540001c8 f9401c09 b100053f 54000160 d280170a "
         "f9429b6b 9b0a2d29 f9001c29 8b090369 f940292a f9402d2b a908ac2a f9402529 f9004c29 aa1b03e0 f9402c29 "
         "f9400c2a aa098149 d28000ea a90a2829 f9400782",
         "a94573fb a9446bf9 a94363f7 a9425bf5"),
        ("libp2p_conn_teardown", "a9af7bfd 910003fd a90153f3 a9025bf5 a90363f7 a9046bf9 a90573fb", 344,
         "9b0b2920 910183e1 cb1b0009 f9000029 f9409c0a f940900b a900ac2a f942936c cb0c0129 d28de9ca f2ba6f4a "
         "f2c0002a 9b0a7d29 d3459129 f9000c29 f9400409 f9428b6a d280d20b 9b0b2929 f9001029 8b09036a f942fd4b "
         "f943054d a907342b f942dd4b f900402b f940380a f9403c0b a9062c2a d2802e0d 9117c129 9b0d316e 9101c1ce "
         "b100057f 9a8e012e 9b0d314f 9101e1ef b100055f 9a8f03ef a902bc2e f9400c09 f940300a a9042829 f9403409 "
         "b940000a a9052829 f9001c3f f9401009 d1000529 f100053f 540001c8 f9401c09 b100053f 54000160 d280170a "
         "f9429b6b 9b0a2d29 f9001c29 8b090369 f940292a f9402d2b a908ac2a f9402529 f9004c29 aa1b03e0 f9402c29 "
         "f9400c2a aa098149 d28000ea a90a2829 f9400782",
         "17ffffb2 f9400a75 b10006bf 540005c0"),
    ),
    "x86_64": (
        ("libp2p_mux_end_frame", "53 55 4154 4155 4156 4157 4881ecd8000000", 489,
         "4889ef 488d742420 4889f8 4c29f8 488906 488b8f38010000 48894e08 488b8f20010000 48894e10 4d8b8720050000 "
         "4c29c0 48b94e6f7ad301000000 480fafc1 48c1e805 89c0 48894618 4869470890060000 49038710050000 48894620 "
         "498b8c07f8050000 48894e70 498b8c0708060000 48894e78 498b8c07b8050000 48898e80000000 4805f0050000 488b4f78 "
         "48894e68 4869d170010000 498d541070 4883f9ff 480f44d0 48895628 31c0 488b4f70 48894e60 4869d170010000 "
         "498d541078 4883f9ff 480f44d0 48895630 48894638 488b4718 48894640 488b4760 48894648 488b4768 48894650 8b07 "
         "48894658 488b4720 4883e801 4883f801 7740 488b4738 4883f8ff 7436 4869c0b8000000 49038730050000 48894638 "
         "498b4c0750 48898e88000000 498b4c0758 48898e90000000 498b4c0748 48898e98000000 4c89ff 488b4658 48c1e020 "
         "480b4618 488986a0000000 48c786a800000007000000 498b5608",
         "eb37 49f7c404000000 742e 4889e8"),
        ("libp2p_q_reset", "53 55 4154 4155 4156 4157 4881ecd8000000", 436,
         "4889ef 488d742420 4889f8 4c29f8 488906 488b8f38010000 48894e08 488b8f20010000 48894e10 4d8b8720050000 "
         "4c29c0 48b94e6f7ad301000000 480fafc1 48c1e805 89c0 48894618 4869470890060000 49038710050000 48894620 "
         "498b8c07f8050000 48894e70 498b8c0708060000 48894e78 498b8c07b8050000 48898e80000000 4805f0050000 488b4f78 "
         "48894e68 4869d170010000 498d541070 4883f9ff 480f44d0 48895628 31c0 488b4f70 48894e60 4869d170010000 "
         "498d541078 4883f9ff 480f44d0 48895630 48894638 488b4718 48894640 488b4760 48894648 488b4768 48894650 8b07 "
         "48894658 488b4720 4883e801 4883f801 7740 488b4738 4883f8ff 7436 4869c0b8000000 49038730050000 48894638 "
         "498b4c0750 48898e88000000 498b4c0758 48898e90000000 498b4c0748 48898e98000000 4c89ff 488b4658 48c1e020 "
         "480b4618 488986a0000000 48c786a800000007000000 498b5608",
         "4881c4d8000000 415f 415e 415d"),
        ("libp2p_conn_teardown", "53 55 4154 4155 4156 4157 4881ecd8000000", 406,
         "4c01ff 488d742420 4889f8 4c29f8 488906 488b8f38010000 48894e08 488b8f20010000 48894e10 4d8b8720050000 "
         "4c29c0 48b94e6f7ad301000000 480fafc1 48c1e805 89c0 48894618 4869470890060000 49038710050000 48894620 "
         "498b8c07f8050000 48894e70 498b8c0708060000 48894e78 498b8c07b8050000 48898e80000000 4805f0050000 488b4f78 "
         "48894e68 4869d170010000 498d541070 4883f9ff 480f44d0 48895628 31c0 488b4f70 48894e60 4869d170010000 "
         "498d541078 4883f9ff 480f44d0 48895630 48894638 488b4718 48894640 488b4760 48894648 488b4768 48894650 8b07 "
         "48894658 488b4720 4883e801 4883f801 7740 488b4738 4883f8ff 7436 4869c0b8000000 49038730050000 48894638 "
         "498b4c0750 48898e88000000 498b4c0758 48898e90000000 498b4c0748 48898e98000000 4c89ff 488b4658 48c1e020 "
         "480b4618 488986a0000000 48c786a800000007000000 498b5608",
         "e977feffff 4c8b6310 4983fcff 0f84c8000000"),
    ),
    "riscv64": (
        ("libp2p_mux_end_frame", "712d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 390,
         "854a 188c 419502b3 0055b023 13853303 0065b423 12053303 0065b823 520cb383 407282b3 001d3337 7a730313 0332 "
         "f4e30313 026282b3 02ee 0202d293 0055bc23 00853283 69000313 026282b3 510cb303 929a 0255b023 005c8333 "
         "5f833603 f9b0 60833603 fdb0 5b833603 e1d0 5f028293 567d 17000693 07853303 0665b423 00c30763 02d302b3 929e "
         "07028293 0255b423 4281 07053303 0665b023 00c30763 02d302b3 929e 07828293 0255b823 0205bc23 01853283 "
         "0455b023 06053283 0455b423 06853283 0455b823 00056283 0455bc23 02053283 12fd 4305 02536c63 03853283 "
         "02c28863 0b800313 026282b3 530cb303 929a 0255bc23 92e6 0502b303 0865b423 0582b303 0865b823 0482b303 "
         "0865bc23 8566 0585b283 0185b303 1282 0062e2b3 0a55b023 429d 0a55b423 008d3603",
         "a01d 0049f293 02028063 419902b3"),
        ("libp2p_q_reset", "712d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 366,
         "854a 188c 419502b3 0055b023 13853303 0065b423 12053303 0065b823 520cb383 407282b3 001d3337 7a730313 0332 "
         "f4e30313 026282b3 02ee 0202d293 0055bc23 00853283 69000313 026282b3 510cb303 929a 0255b023 005c8333 "
         "5f833603 f9b0 60833603 fdb0 5b833603 e1d0 5f028293 567d 17000693 07853303 0665b423 00c30763 02d302b3 929e "
         "07028293 0255b423 4281 07053303 0665b023 00c30763 02d302b3 929e 07828293 0255b823 0205bc23 01853283 "
         "0455b023 06053283 0455b423 06853283 0455b823 00056283 0455bc23 02053283 12fd 4305 02536c63 03853283 "
         "02c28863 0b800313 026282b3 530cb303 929a 0255bc23 92e6 0502b303 0865b423 0582b303 0865b823 0482b303 "
         "0865bc23 8566 0585b283 0185b303 1282 0062e2b3 0a55b023 429d 0a55b423 008d3603",
         "6082 6422 64c2 6962"),
        ("libp2p_conn_teardown", "712d e006 e422 e826 ec4a f04e f452 f856 fc5a e0de e4e2 e8e6 ecea f0ee", 360,
         "00530533 188c 419502b3 0055b023 13853303 0065b423 12053303 0065b823 520cb383 407282b3 001d3337 7a730313 "
         "0332 f4e30313 026282b3 02ee 0202d293 0055bc23 00853283 69000313 026282b3 510cb303 929a 0255b023 005c8333 "
         "5f833603 f9b0 60833603 fdb0 5b833603 e1d0 5f028293 567d 17000693 07853303 0665b423 00c30763 02d302b3 929e "
         "07028293 0255b423 4281 07053303 0665b023 00c30763 02d302b3 929e 07828293 0255b823 0205bc23 01853283 "
         "0455b023 06053283 0455b423 06853283 0455b823 00056283 0455bc23 02053283 12fd 4305 02536c63 03853283 "
         "02c28863 0b800313 026282b3 530cb303 929a 0255bc23 92e6 0502b303 0865b423 0582b303 0865b823 0482b303 "
         "0865bc23 8566 0585b283 0185b303 1282 0062e2b3 0a55b023 429d 0a55b423 008d3603",
         "bd55 0104b983 52fd 0a598163"),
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
