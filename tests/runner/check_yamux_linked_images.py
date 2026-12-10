#!/usr/bin/env python3
"""Bind the Yamux helper and its direct callers in a final runner image."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import runpy
import subprocess
from pathlib import Path

SYMBOL = 'libp2p_yamux_header'
TARGETS = ('linux-x86_64', 'linux-arm64', 'linux-riscv64', 'windows-x86_64', 'windows-arm64',
           'macos-x86_64', 'macos-arm64')
LISTING = re.compile(r'^\s*([0-9a-f]+):\s+([0-9a-f ]+)\s+\t(\S+)(?:\s+(.*))?$')
CALL = re.compile(r'(0x[0-9a-f]+)\b')


def run(*args: str) -> str:
    return subprocess.check_output(args, text=True)


def linked_artifact(target: str, nm: str) -> tuple[Path, int]:
    system, _ = target.split('-', 1)
    directory = Path('build') / target
    runner = directory / ('runner.exe' if system == 'windows' else 'runner')
    if system == 'macos':
        linkmap = runner.with_suffix('.map').read_text()
        objects = {int(n): path for n, path in re.findall(r'^\[\s*(\d+)\]\s+(.+)$', linkmap, re.M)}
        matches = re.findall(r'^0x([0-9A-Fa-f]+)\s+0x[0-9A-Fa-f]+\s+\[\s*(\d+)\]\s+' + SYMBOL + r'$',
                             linkmap, re.M)
        if len(matches) != 1 or not objects.get(int(matches[0][1]), '').endswith('libasm-libp2p.a(libp2p.o)'):
            raise ValueError(f'{runner}: expected one helper from libp2p.o in the native runner link map')
        start = int(matches[0][0], 16)
    else:
        matches = re.findall(r'^([0-9A-Fa-f]+)\s+[tT]\s+' + SYMBOL + r'$',
                             run(nm, '--defined-only', str(runner)), re.M)
        if len(matches) != 1:
            raise ValueError(f'{runner}: expected one linked helper, found {len(matches)}')
        start = int(matches[0], 16)
    return runner, start


def instruction_bytes(isa: str, token: str) -> bytes:
    token = ''.join(token.split())
    if isa == 'x86_64':
        return bytes.fromhex(token)
    return int(token, 16).to_bytes(len(token) // 2, 'little')


def instructions(output: str, isa: str):
    for line in output.splitlines():
        if match := LISTING.fullmatch(line):
            addr, raw, mnemonic, operands = match.groups()
            yield int(addr, 16), instruction_bytes(isa, raw), mnemonic, operands or ''


def regression_model(isa: str) -> dict:
    images = runpy.run_path(str(Path(__file__).with_name('check_yamux_header_artifacts.py')))['IMAGES']
    code = bytearray()
    sites = []
    for token in images[isa].split():
        raw = instruction_bytes(isa, token)
        sites.append({'offset': len(code), 'width': len(raw), 'decode': None})
        code.extend(raw)
    return {'bytes': list(code), 'sites': sites}


def normalize(mnemonic: str, operands: str) -> str:
    operands = re.sub(r'0x[0-9a-f]+', lambda m: str(int(m[0], 16)), operands)
    operand_text = re.sub(r'\s+', '', operands)
    return f'{mnemonic} {operand_text}'.rstrip()


def signed(value: int, width: int) -> int:
    return value - ((value >> (width - 1)) << width)


def direct_target(isa: str, pc: int, code: bytes) -> int | None:
    if isa == 'x86_64' and len(code) == 5 and code[0] == 0xE8:
        return pc + 5 + int.from_bytes(code[1:], 'little', signed=True)
    if len(code) != 4:
        return None
    word = int.from_bytes(code, 'little')
    if isa == 'arm64' and word >> 26 == 0b100101:
        return pc + (signed(word & 0x3ffffff, 26) << 2)
    if isa == 'riscv64' and word & 0xfff == 0xef:  # JAL writes x1
        immediate = (word >> 31) << 20 | ((word >> 12) & 255) << 12
        immediate |= ((word >> 20) & 1) << 11 | ((word >> 21) & 1023) << 1
        return pc + signed(immediate, 21)
    return None


def relocation_addresses(system: str, runner: Path, objdump: str, readobj: str) -> list[int]:
    if system == 'macos':
        headers = run(objdump, '--macho', '--private-headers', str(runner))
        if 'LC_DYLD_CHAINED_FIXUPS' in headers:
            raise ValueError(f'{runner}: unregistered chained-fixup format')
        fixups = run(objdump, '--macho', '--rebase', '--bind', '--weak-bind', '--lazy-bind', str(runner))
        return [int(addr, 16) for addr in re.findall(r'^__\S+\s+__\S+\s+(0x[0-9a-fA-F]+)\s+', fixups, re.M)]
    if system == 'windows':
        records = run(readobj, '--file-headers', '--coff-basereloc', str(runner))
        base = int(re.search(r'^\s*ImageBase:\s+(0x[0-9a-fA-F]+)', records, re.M)[1], 16)
        return [base + int(addr, 16) for addr in re.findall(r'^\s+Address: (0x[0-9a-fA-F]+)', records, re.M)]
    records = run(readobj, '--dynamic-table', '--dyn-relocations', str(runner))
    if re.search(r'\b(?:TEXTREL|RELR)\b', records):
        raise ValueError(f'{runner}: unregistered dynamic text/packed relocations')
    return [int(addr, 16) for addr in re.findall(r'^\s+(0x[0-9a-fA-F]+)\s+R_\S+', records, re.M)]


def check(args: argparse.Namespace) -> None:
    system, isa = args.target.split('-', 1)
    runner, start = linked_artifact(args.target, args.nm)
    model = json.loads(args.model.read_text()) if args.model else regression_model(isa)
    expected = bytes(model['bytes'])
    end = start + len(expected)
    listing = run(args.objdump, '-dr', f'--start-address={start:#x}', f'--stop-address={end:#x}', str(runner))
    if re.search(r'\b(?:R_[A-Z0-9_]+|IMAGE_REL_[A-Z0-9_]+)\b', listing):
        raise ValueError(f'{runner}: unexpected unresolved relocation in the helper')
    actual = list(instructions(listing, isa))
    rows = model['sites']
    if (b''.join(raw for _, raw, _, _ in actual) != expected or
            [(pc - start, len(raw)) for pc, raw, _, _ in actual] !=
            [(row['offset'], row['width']) for row in rows] or
            not actual or actual[-1][2] not in ('ret', 'retq')):
        raise ValueError(f'{runner}: helper bytes or instruction boundaries differ')
    if args.model and isa == 'x86_64':
        for row, (pc, _, mnemonic, operands) in zip(rows, actual):
            if normalize(mnemonic, operands) != row['decode']:
                raise ValueError(f'{runner}: decoded instruction at {pc:#x} differs from the pinned AST')
    decoded = list(instructions(run(args.objdump, '-d', str(runner)), isa))
    addresses = {pc for pc, _, _, _ in decoded}
    callers = []
    for pc, raw, mnemonic, operands in decoded:
        if mnemonic in ('call', 'callq', 'bl', 'jal') and (target := CALL.match(operands)):
            destination = int(target[1], 16)
            if start <= destination < end:
                continuation = pc + len(raw)
                if (destination != start or direct_target(isa, pc, raw) != start or
                        start <= continuation < end or continuation not in addresses):
                    raise ValueError(f'{runner}: invalid helper call at {pc:#x}')
                callers.append((pc, continuation))
    if len(callers) != 7:
        raise ValueError(f'{runner}: expected seven direct helper calls, found {callers}')
    for address in relocation_addresses(system, runner, args.objdump, args.readobj):
        if any(left < address + 8 and address < right for left, right in [(start, end), *callers]):
            raise ValueError(f'{runner}: loader relocation overlaps helper or call at {address:#x}')
    digest = hashlib.sha256(runner.read_bytes()).hexdigest()
    kind = 'equal' if args.model else 'regression'
    print(f'{args.target} {SYMBOL} {kind} image {start:#x}..{end:#x}; runner sha256 {digest}')
    for pc, continuation in callers:
        print(f'call {pc:#x} -> {start:#x}; resumes {continuation:#x}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('target', choices=TARGETS)
    parser.add_argument('--model', type=Path, help='independently pinned model export for the target ISA')
    parser.add_argument('--objdump', default='llvm-objdump')
    parser.add_argument('--nm', default='llvm-nm')
    parser.add_argument('--readobj', default='llvm-readobj')
    check(parser.parse_args())
