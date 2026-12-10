#!/usr/bin/env python3
"""Check helper code in linked test artifacts for every supported build.

Linux/Windows checks use the actual runner executables. macOS cross builds do
not produce runners, so they use a linked synthetic dylib and lld's map. This
is a regression check, not an independently pinned equal-proof closure or a
claim about the dynamic loader or a distributed application artifact.
"""
import re
import runpy
import subprocess
from pathlib import Path

IMAGES = runpy.run_path(str(Path(__file__).with_name("check_yamux_header_artifacts.py")))["IMAGES"]


def run(*args: str) -> str:
    return subprocess.check_output(args, text=True)


def linked_artifact(os_name: str, isa: str) -> tuple[Path, int]:
    directory = Path('build') / f'{os_name}-{isa}'
    if os_name == 'macos':
        output = directory / 'yamux-verification.dylib'
        mapping = directory / 'yamux-verification.map'
        run('ld64.lld', '-dylib', '-arch', isa, '-platform_version', 'macos', '11.0',
            '11.0', '-undefined', 'dynamic_lookup', '-map', str(mapping), '-o', str(output),
            str(directory / 'libp2p.o'))
        matches = re.findall(r'^0x([0-9A-Fa-f]+)\s+0x[0-9A-Fa-f]+\s+\[\s*\d+\]\s+'
                             r'libp2p_yamux_header$', mapping.read_text(), re.M)
    else:
        output = directory / ('runner.exe' if os_name == 'windows' else 'runner')
        matches = re.findall(r'^([0-9A-Fa-f]+)\s+[tT]\s+libp2p_yamux_header$',
                             run('llvm-nm', '-a', str(output)), re.M)
    if len(matches) != 1:
        raise ValueError(f'{output}: expected exactly one linked helper, found {len(matches)}')
    return output, int(matches[0], 16)


def check(os_name: str, isa: str) -> None:
    output, start = linked_artifact(os_name, isa)
    expected = IMAGES[isa].split()
    byte_count = sum(len(word) // 2 for word in expected)
    disassembly = run('llvm-objdump', '-dr', f'--start-address={start:#x}',
                      f'--stop-address={start + byte_count:#x}', str(output))
    actual = []
    for line in disassembly.splitlines():
        if re.search(r'\bR_[A-Z0-9_]+\b', line):
            raise ValueError(f'{output}: relocation within helper: {line}')
        match = re.match(r'\s*([0-9a-f]+):\s+([0-9a-f ]+)\s+\t([^\s]+)', line)
        if match:
            address = int(match.group(1), 16)
            if not start <= address < start + byte_count:
                raise ValueError(f'{output}: unexpected instruction address {address:#x}')
            actual.append((''.join(match.group(2).split()), match.group(3)))
    if [word for word, _ in actual] != expected or not actual or actual[-1][1] not in ('ret', 'retq'):
        raise ValueError(f'{output}: linked helper image differs: {actual}')
    # Direct calls to this private helper must resume outside its instruction
    # interval. On AArch64 and RISC-V the link register receives PC + 4;
    # x86 CALL pushes the address following its encoded instruction.
    calls = []
    for line in run('llvm-objdump', '-d', str(output)).splitlines():
        match = re.match(r'\s*([0-9a-f]+):\s+([0-9a-f ]+)\s+\t'
                         r'(callq?|bl|jal)\s+0x([0-9a-f]+)\b', line)
        if match and int(match.group(4), 16) == start:
            address = int(match.group(1), 16)
            size = len(''.join(match.group(2).split())) // 2
            expected_size = 5 if isa == 'x86_64' else 4
            if size != expected_size or start <= address + size < start + byte_count:
                raise ValueError(f'{output}: invalid helper call continuation: {line}')
            calls.append((address, address + size))
    if len(calls) != 7:
        raise ValueError(f'{output}: expected seven direct helper calls, found {calls}')
    print(f'{os_name}-{isa}: linked helper at {start:#x}, '
          f'{len(calls)} call continuations outside [{start:#x}, {start + byte_count:#x}) '
          f'({output.name})')


if __name__ == '__main__':
    for os_name, isas in (('linux', ('x86_64', 'arm64', 'riscv64')),
                          ('windows', ('x86_64', 'arm64')),
                          ('macos', ('x86_64', 'arm64'))):
        for isa in isas:
            check(os_name, isa)
