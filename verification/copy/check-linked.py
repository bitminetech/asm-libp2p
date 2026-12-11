#!/usr/bin/env python3
"""Compare the complete linked helper with the exported Lean image."""

import argparse
import hashlib
import json
import re
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests/verify'))
from varint_put_linked_image import TARGETS, linked_address, text_bytes

SYMBOL = 'libp2p_copy'


def macos_arm64_address(runner, size):
    # ld64 assigns the first atom to ltmp0 and emits the same-address
    # local function name with zero length.
    linkmap = runner.with_suffix('.map').read_text()
    objects = {int(index): path for index, path in re.findall(
        r'^\[\s*(\d+)\]\s+(.+)$', linkmap, re.M)}
    rows = [(int(addr, 16), int(length, 16), int(index), name)
            for addr, length, index, name in re.findall(
                r'^0x([0-9a-fA-F]+)\s+0x([0-9a-fA-F]+)\s+\[\s*(\d+)\]\s+(\S+)$',
                linkmap, re.M)]
    entries = [(addr, length, index) for addr, length, index, name in rows if name == SYMBOL]
    if len(entries) != 1:
        raise ValueError('expected one macOS arm64 copy entry')
    start, extent, member = entries[0]
    if not objects.get(member, '').endswith('libasm-libp2p.a(libp2p.o)'):
        raise ValueError('copy entry must be owned by the linked core')
    if extent >= size:
        return start
    owners = [(length, name) for addr, length, index, name in rows
              if addr == start and index == member and length != 0]
    if extent != 0 or len(owners) != 1 or owners[0][1] != 'ltmp0' or owners[0][0] < size:
        raise ValueError('expected one owning atom starting at the copy entry')
    end = start + owners[0][0]
    successors = [addr for addr, _, index, name in rows
                  if index == member and name == 'libp2p_zero']
    if successors != [end] or any(start < addr < end and length for addr, length, _, _ in rows):
        raise ValueError('copy atom does not end at the next core entry')
    return start


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('target', choices=TARGETS)
    parser.add_argument('--model', type=Path, required=True)
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--nm', default='llvm-nm')
    args = parser.parse_args()

    os_name, isa = args.target.split('-', 1)
    runner = args.build / args.target / ('runner.exe' if os_name == 'windows' else 'runner')
    expected = bytes(json.loads(args.model.read_text())[isa])
    if args.target == 'macos-arm64':
        address = macos_arm64_address(runner, len(expected))
    else:
        address = linked_address(runner, args.target, len(expected), args.nm, symbol=SYMBOL)
    actual = text_bytes(runner, address, len(expected), args.objdump)
    if actual != expected:
        raise ValueError(f'{args.target}: {SYMBOL} linked bytes differ at {address:#x}')
    print(json.dumps({
        'target': args.target,
        'entry': SYMBOL,
        'address': address,
        'image_sha256': hashlib.sha256(actual).hexdigest(),
        'image_bytes': len(actual),
        'runner_sha256': hashlib.sha256(runner.read_bytes()).hexdigest(),
    }, sort_keys=True))


if __name__ == '__main__':
    main()
