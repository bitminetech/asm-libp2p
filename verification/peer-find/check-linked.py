#!/usr/bin/env python3
"""Bind the reviewed peer lookup, its nested comparator and its two actual callers."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
SHARED = runpy.run_path(str(ROOT / 'tests/verify/wake_at_linked_image.py'))
ENTRY = 'libp2p_peer_find'
CALLER = 'libp2p_peer_bind'
CALLEE = 'libp2p_compare'
CALLS = {'call', 'callq', 'bl', 'jal'}
BRANCH = re.compile(r'^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)')
LAYOUT = {
    'x86_64': {
        'callee': (0x90, -31968),
        'frame': (10, '4881ece8000000'),
        'setup': '4c89ff 488db320060000 488d9318060000 488d4c2420',
        'callers': (
            (0x10f, '488b6c2420 4885ed 0f840c010000 4c01fd'),
            (0x20d, '488b6c2420 4885ed 7412 4c01fd'),
        ),
        'absent': (3, 'je', 0x22e),
    },
    'arm64': {
        'callee': (0x7c, -30928),
        'frame': (0, 'a9ae7bfd'),
        'setup': 'aa1b03e0 91188261 91186262 910183e3',
        'callers': (
            (0xc0, 'f94033f4 b4000794 8b140374'),
            (0x190, 'f94033f4 b4000114 8b140374'),
        ),
        'absent': (2, 'cbz', 0x1b8),
    },
    'riscv64': {
        'callee': (0x64, -22080),
        'frame': (0, '7169'),
        'setup': '8566 62048593 61848613 1894',
        'callers': (
            (0x96, '7946 0c090163 9966'),
            (0x140, '7946 00090c63 9966'),
        ),
        'absent': (2, 'beqz', 0x15e),
    },
}


def edge(operation):
    found = BRANCH.match(operation)
    return (found[1], int(found[2], 16)) if found else None


def check_callers(rows, layout, caller, entry, size):
    at = {address: index for index, (address, _, _) in enumerate(rows)}
    frame_offset, frame_bytes = layout['frame']
    if rows[at[caller + frame_offset]][1] != frame_bytes:
        raise ValueError('peer_bind frame differs')
    expected = {caller + offset for offset, _ in layout['callers']}
    actual = set()
    for pc, _, operation in rows:
        branch = edge(operation)
        if branch and not entry <= pc < entry + size and entry <= branch[1] < entry + size:
            actual.add(pc)
    if actual != expected:
        raise ValueError('peer_bind caller set differs')
    setup = layout['setup'].split()
    skip_index, skip_mnemonic, skip_offset = layout['absent']
    for offset, to_check in layout['callers']:
        i = at[caller + offset]
        follow = to_check.split()
        branch = edge(rows[i][2])
        if (branch is None or branch[0] not in CALLS or branch[1] != entry or
                [raw for _, raw, _ in rows[i - len(setup):i]] != setup or
                [raw for _, raw, _ in rows[i + 1:i + 1 + len(follow)]] != follow or
                edge(rows[i + skip_index][2]) != (skip_mnemonic, caller + skip_offset)):
            raise ValueError(f'peer_bind argument, result or branch differs at {offset:#x}')


def vector_address(runner, system, nm, symbol):
    if system == "macos":
        linkmap = runner.with_suffix(".map").read_text()
        objects = dict(re.findall(r"^\[\s*(\d+)\]\s+(.+)$", linkmap, re.M))
        found = re.findall(r"^0x([0-9a-fA-F]+)\s+0x[0-9a-fA-F]+\s+\[\s*(\d+)\]\s+"
                           + re.escape(symbol) + r"$", linkmap, re.M)
        if len(found) != 1 or Path(objects.get(found[0][1], "")).name != "peer-find-test.o":
            raise ValueError(f"{runner}: expected one map definition of {symbol} in the vector object")
        return int(found[0][0], 16)
    symbols = subprocess.check_output([nm, "--defined-only", str(runner)], text=True)
    found = re.findall(r"^([0-9a-fA-F]+)\s+[tT]\s+" + re.escape(symbol) + r"$",
                       symbols, re.M)
    if len(found) != 1:
        raise ValueError(f"{runner}: expected one definition of {symbol}")
    return int(found[0], 16)


def check_lookup(runner, args, isa, blobs, addresses):
    layout = LAYOUT[isa]
    cmp = blobs[CALLEE]
    for symbol, contents in blobs.items():
        if SHARED['text_bytes'](runner, addresses[symbol], len(contents), args.objdump) != contents:
            raise ValueError(f'{args.target}: {symbol} differs from the checked image')
    entry, compare = addresses[ENTRY], addresses[CALLEE]
    at, delta = layout['callee']
    rows = SHARED['disassembly'](runner, args.objdump, isa)
    inner = [edge(operation) for pc, _, operation in rows if pc == entry + at]
    if compare - entry != delta or len(inner) != 1 or inner[0] is None or inner[0][0] not in CALLS or inner[0][1] != compare:
        raise ValueError(f'{args.target}: compare edge differs')
    compare_checker = runpy.run_path(str(ROOT / 'verification/byte-comparison/check-linked.py'))
    if compare_checker['call_target'](isa, compare, cmp) != addresses['libp2p_equal']:
        raise ValueError(f'{args.target}: compare-to-equal edge differs')
    return rows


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
    layout = LAYOUT[isa]
    images = json.loads(args.model.read_text())
    blobs = {ENTRY: bytes(images[isa]), CALLEE: bytes(images['compare'][isa]),
             'libp2p_equal': bytes(images['equal'][isa])}
    addresses = {symbol: SHARED['linked_address'](runner, args.target, len(contents), args.nm, symbol)
                 for symbol, contents in blobs.items()}
    rows = check_lookup(runner, args, isa, blobs, addresses)
    entry, compare = addresses[ENTRY], addresses[CALLEE]
    vector_sites = {name: vector_address(vectors, os_name, args.nm, name) for name in blobs}
    vector_rows = check_lookup(vectors, args, isa, blobs, vector_sites)
    direct_name = ('_' if os_name == 'macos' else '') + 'test_peer_find'
    direct = vector_address(vectors, os_name, args.nm, direct_name)
    branch = [edge(op) for pc, _, op in vector_rows if pc == direct]
    if (len(branch) != 1 or branch[0] is None or branch[0][0] not in {'j', 'jmp', 'jmpq', 'b'}
            or branch[0][1] != vector_sites[ENTRY]):
        raise ValueError(f'{args.target}: direct vector entry must tail-branch to {ENTRY}')
    caller = SHARED['linked_address'](runner, args.target, layout['absent'][2] + 1, args.nm, CALLER)
    check_callers(rows, layout, caller, entry, len(blobs[ENTRY]))
    print(json.dumps({
        'target': args.target,
        'entry': ENTRY,
        'address': entry,
        'vectors_sha256': hashlib.sha256(vectors.read_bytes()).hexdigest(),
        'caller': caller,
        'caller_sites': [offset for offset, _ in layout['callers']],
        'compare': compare,
        'equal': addresses['libp2p_equal'],
        'images_sha256': {symbol: hashlib.sha256(contents).hexdigest() for symbol, contents in blobs.items()},
        'runner_sha256': hashlib.sha256(runner.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == '__main__':
    main()
