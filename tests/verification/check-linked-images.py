#!/usr/bin/env python3
"""Compare a linked runner's local instruction image using its symbol or link map.

This is an artifact regression check, not a proof of runtime loader behavior.
"""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument('target', choices=('linux-x86_64', 'linux-arm64', 'linux-riscv64',
                                      'windows-x86_64', 'windows-arm64',
                                      'macos-x86_64', 'macos-arm64'))
parser.add_argument('--objdump', default='llvm-objdump')
parser.add_argument('--nm', default='llvm-nm')
args = parser.parse_args()
os_name, isa = args.target.split('-', 1)
runner = Path('build') / args.target / ('runner.exe' if os_name == 'windows' else 'runner')
specs = json.loads(Path('tests/verification/object-images.json').read_text())
inst = re.compile(r'^\s*([0-9a-f]+):\s+([0-9a-f ]+)\s+\t([^\s]+)')
for symbol, profiles in specs.items():
    profile = profiles[isa]
    expected = profile.get('linked_instructions', profile['instructions']).split()
    if os_name == 'macos':
        linkmap = runner.with_suffix('.map').read_text()
        objects = {int(n): path for n, path in re.findall(r'^\[\s*(\d+)\]\s+(.+)$', linkmap, re.M)}
        candidates = re.findall(r'^0x([0-9A-Fa-f]+)\s+0x([0-9A-Fa-f]+)\s+\[\s*(\d+)\]\s+' + re.escape(symbol) + r'$', linkmap, re.M)
        if len(candidates) != 1:
            raise SystemExit(f'{args.target}: expected exactly one link-map symbol for {symbol}, got {len(candidates)}')
        address_text, size_text, object_index = candidates[0]
        if not objects.get(int(object_index), '').endswith('libasm-libp2p.a(libp2p.o)'):
            raise SystemExit(f'{args.target}: link-map symbol is not from libp2p.o')
        address, size = int(address_text, 16), int(size_text, 16)
    else:
        symbols = subprocess.check_output([args.nm, '--defined-only', str(runner)], text=True)
        candidates = re.findall(r'^([0-9a-fA-F]+)\s+[tT]\s+' + re.escape(symbol) + r'$', symbols, re.M)
        if len(candidates) != 1:
            raise SystemExit(f'{args.target}: expected exactly one linked symbol for {symbol}, got {len(candidates)}')
        address, size = int(candidates[0], 16), sum(len(part) // 2 for part in expected)
    expected_size = sum(len(part) // 2 for part in expected)
    if size < expected_size:
        raise SystemExit(f'{args.target}: {symbol} exceeds its link-map extent')
    listing = subprocess.check_output([args.objdump, '-d', f'--start-address={address}',
                                       f'--stop-address={address + expected_size}', str(runner)], text=True)
    actual = []
    offsets = []
    for line in listing.splitlines():
        if m := inst.match(line):
            offsets.append(int(m.group(1), 16) - address)
            actual.append(''.join(m.group(2).split()))
    expected_offsets, cursor = [], 0
    for part in expected:
        expected_offsets.append(cursor)
        cursor += len(part) // 2
    if actual != expected or offsets != expected_offsets:
        raise SystemExit(f'{args.target}: linked {symbol} differs: {list(zip(offsets, actual))}')
    digest = hashlib.sha256(runner.read_bytes()).hexdigest()
    print(f'{args.target}: {symbol} linked at {address:#x}, {expected_size} bytes; runner sha256 {digest}')
