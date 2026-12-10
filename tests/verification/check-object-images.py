#!/usr/bin/env python3
"""Check unlinked instruction images and relocations; not a linked-code proof."""
import json
import re
import subprocess
from pathlib import Path

specs = json.loads(Path('tests/verification/object-images.json').read_text())
targets = [(os_name, isa) for os_name, isas in (
    ('linux', ('x86_64', 'arm64', 'riscv64')),
    ('windows', ('x86_64', 'arm64')),
    ('macos', ('x86_64', 'arm64')),
) for isa in isas]
label = re.compile(r'^([0-9a-f]+) <([^>]+)>:$')
insn = re.compile(r'^\s*([0-9a-f]+):\s+([0-9a-f ]+)\s+\t([^\s]+)')
reloc = re.compile(r'^\s*([0-9a-f]+):\s+(R_[A-Z0-9_]+)\s+(\S+)')

for os_name, isa in targets:
    target = f'{os_name}-{isa}'
    listing = subprocess.check_output(['llvm-objdump', '-dr', f'build/{target}/libp2p.o'], text=True)
    lines = listing.splitlines()
    labels = {m.group(2): int(m.group(1), 16) for line in lines if (m := label.fullmatch(line))}
    for symbol, profiles in specs.items():
        profile = profiles[isa]
        if symbol not in labels:
            raise SystemExit(f'{target}: missing {symbol}')
        start = labels[symbol]
        marker = next(i for i, line in enumerate(lines) if label.fullmatch(line) and
                      label.fullmatch(line).group(2) == symbol)
        actual, relocations = [], []
        returned = False
        for line in lines[marker + 1:]:
            if m := reloc.match(line):
                address, kind, destination = m.groups()
                if destination not in labels:
                    raise SystemExit(f'{target}: {symbol}: relocation target {destination} unavailable')
                relocations.append([int(address, 16) - start, kind, labels[destination] - start])
            elif m := insn.match(line):
                _, machine, mnemonic = m.groups()
                if returned:
                    break
                actual.append(''.join(machine.split()))
                returned = mnemonic in ('ret', 'retq')
        if not returned or actual != profile['instructions'].split():
            raise SystemExit(f'{target}: {symbol}: image differs: {actual}')
        if relocations != profile['relocations']:
            raise SystemExit(f'{target}: {symbol}: relocations differ: {relocations}')
        print(f'{target}: {symbol} object image and relocations match')
