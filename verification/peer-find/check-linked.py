#!/usr/bin/env python3
"""Bind the reviewed peer lookup, its nested comparator and its two actual callers."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[2]
SHARED = runpy.run_path(str(ROOT / 'tests/verify/wake_at_linked_image.py'))
ENTRY = 'libp2p_peer_find'
CALLER = 'libp2p_peer_bind'
CALLEE = 'libp2p_compare'
CALLS = {'call', 'callq', 'bl', 'jal'}
BRANCH = re.compile(r'^(callq?|jal|j[a-z.]*|bl|b[a-z.]*|cbn?z|tbn?z) (?:[^, ]+, )*(0x[0-9a-f]+)(?:\s|$)')
LAYOUT = {
    'x86_64': {
        'callee': (0x90, -31952),
        'frame': (10, '4881ece8000000'),
        'setup': '4c89ff 488db320060000 488d9318060000 488d4c2420',
        'callers': (
            (0x10f, '488b6c2420 4885ed 0f840c010000 4c01fd'),
            (0x20d, '488b6c2420 4885ed 7412 4c01fd'),
        ),
        'absent': (3, 'je', 0x22e),
    },
    'arm64': {
        'callee': (0x7c, -30896),
        'frame': (0, 'a9ae7bfd'),
        'setup': 'aa1b03e0 91188261 91186262 910183e3',
        'callers': (
            (0xc0, 'f94033f4 b4000794 8b140374'),
            (0x190, 'f94033f4 b4000114 8b140374'),
        ),
        'absent': (2, 'cbz', 0x1b8),
    },
    'riscv64': {
        'callee': (0x64, -22064),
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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('target', choices=SHARED['TARGETS'])
    parser.add_argument('--model', required=True, type=Path)
    parser.add_argument('--compare-model', required=True, type=Path)
    parser.add_argument('--equal-model', required=True, type=Path)
    parser.add_argument('--build', default=ROOT / 'build', type=Path)
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--nm', default='llvm-nm')
    args = parser.parse_args()
    os_name, isa = args.target.split('-', 1)
    runner = args.build / args.target / ('runner.exe' if os_name == 'windows' else 'runner')
    layout = LAYOUT[isa]
    model = bytes(json.loads(args.model.read_text())[isa])
    cmp = bytes(json.loads(args.compare_model.read_text())[isa])
    equal = bytes(json.loads(args.equal_model.read_text())[isa])
    blobs = {ENTRY: model, CALLEE: cmp, 'libp2p_equal': equal}
    addresses = {symbol: SHARED['linked_address'](runner, args.target, len(contents), args.nm, symbol)
                 for symbol, contents in blobs.items()}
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
    caller = SHARED['linked_address'](runner, args.target, layout['absent'][2] + 1, args.nm, CALLER)
    check_callers(rows, layout, caller, entry, len(model))
    print(json.dumps({
        'target': args.target,
        'entry': entry,
        'caller': caller,
        'caller_sites': [offset for offset, _ in layout['callers']],
        'compare': compare,
        'equal': addresses['libp2p_equal'],
        'images_sha256': {symbol: hashlib.sha256(contents).hexdigest() for symbol, contents in blobs.items()},
        'runner_sha256': hashlib.sha256(runner.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == '__main__':
    main()
