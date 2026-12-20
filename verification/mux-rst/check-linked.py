#!/usr/bin/env python3
"""Bind the queue leaf, its two argument setups and the test executable."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
SHARED = runpy.run_path(str(ROOT / 'tests/verify/wake_at_linked_image.py'))
ENTRY = 'libp2p_mux_rst'
CALLS = {'call', 'callq', 'bl', 'jal'}
BRANCH = re.compile(r'^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)')
# Prologue through the saved arguments, call offset, queue/input
# materialization (including the mplex header conversion), and continuation.
LAYOUT = {
    'x86_64': (
        '4883ec48 48893c24 4889742408 4889542410 488b0e 4801f9 48894c2430 488b81f0050000',
        '4881ec08010000 48897c2410 4889542418 48894c2420 4889742438 4c8b06 4c89442430 4c8b4e10 49c7c201000000 49c1e214',
        (0x10e, '488b7c2430 4881c760060000 488d742420', 'eb07'),
        (318, '4c8b442458 4983f800 0f85be020000 488b7c2410 4c8b442430 4901f8 488b742438 4c8b4e08 4983c105 4c894c2440 4981c060060000 4c89442448 488b7c2448 488d742440', 'e97f020000'),
    ),
    'arm64': (
        'a9bb7bfd 910003fd a90107e0 f90013e2 f9400023 8b030003 f90023e3 f942f864',
        'a9b07bfd 910003fd f9000be0 f9000fe2 f90013e3 f9001fe1 f9400024 f9001be4 f9400825',
        (0xe4, 'f94023e0 91198000 9100c3e1', '14000003'),
        (264, 'f9402fe4 f100009f 54001141 f9400be0 f9401be4 8b000084 f9401fe1 f9400425 910014a5 f90023e5 91198084 f90027e4 f94027e0 910103e1', '1400007d'),
    ),
    'riscv64': (
        'fb010113 00113023 00a13823 00b13c23 02c13023 0005b683 00d506b3 04d13023',
        'f0010113 00113423 00a13823 00c13c23 02d13023 02b13c23 0005b703 02e13823 0105b783',
        (0xe8, '04013503 66050513 03010593', '00c0006f'),
        (244, '05813703 20071e63 01013503 03013703 00a70733 03813583 0085b783 00578793 04f13023 66070713 04e13423 04813503 04010593', '1e80006f'),
    ),
}


def edge(operation):
    found = BRANCH.match(operation)
    return (found[1], int(found[2], 16)) if found else None


def check_callers(args, rows, isa, entry, size):
    positions = {address: i for i, (address, _, _) in enumerate(rows)}
    yamux_frame, mplex_frame, yamux, mplex = LAYOUT[isa]
    callers = {}
    for name, prologue, (offset, setup, continuation) in (
            ('libp2p_yamux_stream', yamux_frame, yamux), ('libp2p_mplex_frame', mplex_frame, mplex)):
        base = SHARED['linked_address'](args.runner, args.target, offset + 4, args.nm, name)
        start, call = positions[base], positions[base + offset]
        if [raw for _, raw, _ in rows[start:start + len(prologue.split())]] != prologue.split():
            raise ValueError(f'{name}: wrong frame or saved connection')
        branch = edge(rows[call][2])
        if (not branch or branch[0] not in CALLS or branch[1] != entry or
                [raw for _, raw, _ in rows[call - len(setup.split()):call]] != setup.split() or
                rows[call + 1][1] != continuation):
            raise ValueError(f'{name}: wrong reset call, arguments or continuation')
        callers[name] = base + offset
    incoming = set()
    for pc, _, op in rows:
        branch = edge(op)
        if branch and not entry <= pc < entry + size and entry <= branch[1] < entry + size:
            incoming.add(pc)
    if incoming != set(callers.values()):
        raise ValueError('unexpected call or branch into reset queue routine')
    return callers


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "mux-rst-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('target', choices=SHARED['TARGETS'])
    parser.add_argument('--model', required=True, type=Path)
    parser.add_argument('--runner', required=True, type=Path)
    parser.add_argument('--vectors-runner', required=True, type=Path)
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--nm', default='llvm-nm')
    args = parser.parse_args()
    os_name, isa = args.target.split('-', 1)
    runner, vectors = args.runner, args.vectors_runner
    model = bytes(json.loads(args.model.read_text())[isa])
    entry = SHARED['linked_address'](runner, args.target, len(model), args.nm, ENTRY)
    vector_entry = vector_address(vectors, os_name, args.nm, ENTRY)
    for binary, pc in ((runner, entry), (vectors, vector_entry)):
        if SHARED['text_bytes'](binary, pc, len(model), args.objdump) != model:
            raise ValueError(f'{binary}: queue image differs from checked bytes')
    rows = SHARED['disassembly'](runner, args.objdump, isa)
    callers = check_callers(args, rows, isa, entry, len(model))
    vector_rows = SHARED['disassembly'](vectors, args.objdump, isa)
    direct_name = ('_' if os_name == 'macos' else '') + 'test_mux_rst'
    direct = vector_address(vectors, os_name, args.nm, direct_name)
    branch = [edge(op) for pc, _, op in vector_rows if pc == direct]
    if (len(branch) != 1 or branch[0] is None or branch[0][0] not in {'j', 'jmp', 'jmpq', 'b'}
            or branch[0][1] != vector_entry):
        raise ValueError(f'{args.target}: direct vector entry must tail-branch to {ENTRY}')
    print(json.dumps({
        'target': args.target,
        'entry': ENTRY,
        'address': entry,
        'vectors_sha256': hashlib.sha256(vectors.read_bytes()).hexdigest(),
        'callers': callers,
        'image_sha256': hashlib.sha256(model).hexdigest(),
        'runner_sha256': hashlib.sha256(runner.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == '__main__':
    main()
