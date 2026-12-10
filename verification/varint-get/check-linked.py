#!/usr/bin/env python3
"""Compare the complete linked helper with the exported Lean image."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tests/verify'))
from varint_put_linked_image import TARGETS, linked_address, text_bytes

SYMBOL = 'libp2p_varint_get'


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
