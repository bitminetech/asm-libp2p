#!/usr/bin/env python3
"""Bind the modeled varint writer to its location in a linked runner."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[2]
SYMBOL = 'libp2p_varint_put'
TARGETS = ('linux-x86_64', 'linux-arm64', 'linux-riscv64',
           'windows-x86_64', 'windows-arm64', 'macos-x86_64', 'macos-arm64')


def expected_image(isa):
    model = {'arm64': 'ARM64', 'x86_64': 'X86_64', 'riscv64': 'RISCV64'}[isa]
    width = 4 if isa == 'arm64' else 1
    source = (ROOT / f'lean/Models/VarintPut{model}.lean').read_text()
    match = re.search(r'def image : List (?:UInt8|\(BitVec 32\)) :=\s*\[([^]]+)\]', source)
    if not match:
        raise ValueError(f'missing {model} model image')
    return b''.join(int(word, 16).to_bytes(width, 'little')
                    for word in re.findall(r'0x[0-9a-fA-F]+', match.group(1)))


def linked_address(runner, target, size, nm, symbol=None):
    if symbol is None:
        symbol = SYMBOL
    if target.startswith('macos-'):
        linkmap = runner.with_suffix('.map').read_text()
        objects = {int(index): path for index, path in re.findall(r'^\[\s*(\d+)\]\s+(.+)$', linkmap, re.M)}
        symbols = re.findall(
            r'^0x([0-9A-Fa-f]+)\s+0x([0-9A-Fa-f]+)\s+\[\s*(\d+)\]\s+' + re.escape(symbol) + r'$', linkmap, re.M)
        if len(symbols) != 1:
            raise ValueError(f'{target}: missing or duplicate link-map symbol')
        address, extent, index = (int(value, radix) for value, radix in zip(symbols[0], (16, 16, 10)))
        if extent < size or not objects.get(index, '').endswith('libasm-libp2p.a(libp2p.o)'):
            raise ValueError(f'{target}: symbol does not name the linked archive member and extent')
        return address
    symbols = subprocess.check_output([nm, '--defined-only', str(runner)], text=True)
    addresses = re.findall(r'^([0-9a-fA-F]+)\s+[tT]\s+' + re.escape(symbol) + r'$', symbols, re.M)
    if len(addresses) != 1:
        raise ValueError(f'{target}: missing or duplicate linked text symbol')
    return int(addresses[0], 16)


def text_bytes(runner, address, size, objdump):
    section = '__text' if runner.parent.name.startswith('macos-') else '.text'
    listing = subprocess.check_output([objdump, '-s', '-j', section, str(runner)], text=True)
    result = {}
    for line in listing.splitlines():
        match = re.match(r'^\s*([0-9A-Fa-f]+) ((?:[0-9A-Fa-f]{2,8} ){1,4})', line)
        if match:
            start = int(match[1], 16)
            for offset, byte in enumerate(bytes.fromhex(match[2])):
                if address <= start + offset < address + size:
                    result[start + offset] = byte
    return bytes(result[index] for index in range(address, address + size))


# Branch targets are normalized to image-relative offsets.
X86_INSTRUCTIONS = (
    (0, 3, 'mov rdx, qword ptr [rdi]'),
    (3, 8, 'mov qword ptr [rsi + 0x8], 0x0'),
    (11, 8, 'mov qword ptr [rsi + 0x10], 0x0'),
    (19, 4, 'lea rcx, [rsi + 0x8]'),
    (23, 7, 'cmp rdx, 0x80'),
    (30, 2, 'jb +50'),
    (32, 2, 'mov eax, edx'),
    (34, 5, 'or eax, 0x80'),
    (39, 2, 'mov byte ptr [rcx], al'),
    (41, 3, 'inc rcx'),
    (44, 4, 'shr rdx, 0x7'),
    (48, 2, 'jmp +23'),
    (50, 2, 'mov byte ptr [rcx], dl'),
    (52, 3, 'inc rcx'),
    (55, 3, 'sub rcx, rsi'),
    (58, 4, 'sub rcx, 0x8'),
    (62, 3, 'mov qword ptr [rsi], rcx'),
    (65, 2, 'xor eax, eax'),
    (67, 1, 'ret'),
)


def check_x86_disassembly(runner, address, size, objdump, expected=X86_INSTRUCTIONS):
    listing = subprocess.check_output(
        [objdump, '-d', '--x86-asm-syntax=intel', f'--start-address={address:#x}',
         f'--stop-address={address + size:#x}', str(runner)], text=True)
    decoded = []
    for line in listing.splitlines():
        match = re.match(r'^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s+)+)([a-z].*)$', line)
        if not match:
            continue
        offset = int(match[1], 16) - address
        if not 0 <= offset < size:
            continue
        operation = ' '.join(match[3].split())
        branch = re.match(r'^(jb|je|jne|jmp) (0x[0-9a-f]+)(?: |$)', operation)
        if branch:
            operation = f'{branch[1]} +{int(branch[2], 16) - address}'
        decoded.append((offset, len(bytes.fromhex(match[2])), operation))
    if tuple(decoded) != expected:
        raise ValueError(f'{runner}: x86 instruction decode differs: {decoded}')
    return len(decoded)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('target', choices=TARGETS)
    parser.add_argument('--build', type=Path, default=ROOT / 'build')
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--nm', default='llvm-nm')
    args = parser.parse_args()
    os_name, isa = args.target.split('-', 1)
    runner = args.build / args.target / ('runner.exe' if os_name == 'windows' else 'runner')
    expected = expected_image(isa)
    address = linked_address(runner, args.target, len(expected), args.nm)
    actual = text_bytes(runner, address, len(expected), args.objdump)
    if actual != expected:
        raise ValueError(f'{args.target}: linked instruction bytes differ at {address:#x}')
    decoded = {'decoded_instructions': check_x86_disassembly(runner, address, len(actual), args.objdump)} if isa == 'x86_64' else {}
    print(json.dumps({'target': args.target, 'entry': SYMBOL, 'address': address, **decoded,
                      'image_sha256': hashlib.sha256(actual).hexdigest(),
                      'image_bytes': len(actual),
                      'runner_sha256': hashlib.sha256(runner.read_bytes()).hexdigest()},
                     sort_keys=True))


if __name__ == '__main__':
    main()
