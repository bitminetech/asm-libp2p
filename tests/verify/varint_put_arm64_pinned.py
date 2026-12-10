#!/usr/bin/env python3
"""Replay a varint writer baseline against a separate immutable checkout."""

import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile


PROFILES = {
    'arm64': ('ARM64', ('actual_first_return_output', 'decoded_execution_retires')),
    'riscv64': ('RISCV64', ('actual_scheduled_fixed_output', 'fetch_site')),
    'x86_64': ('X86_64', ('actual_scheduled_reference', 'image_decode', 'encoded_extents')),
}
FIXED = (
    '.gitmodules', 'lean/Imports', 'lean-toolchain', 'lakefile.toml',
    'lake-manifest.json', 'platform', 'tests/verify',
    'lean/Proofs/Baseline.lean', 'lean/Reference/VarintPut.lean',
    '.github/workflows/varint-put-arm64-equal.yml',
)


def run(*command, **kwargs):
    return subprocess.run(command, check=True, text=True, **kwargs)


def output(*command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def git(repo, *command):
    return output('git', '-C', str(repo), *command)


def requirements_text(candidate, revision):
    document = git(candidate, 'show', f'{revision}:docs/reference/peer-ids.md')
    section = re.search(r'^## Function `libp2p_varint_put`\n.*?(?=^## Function `|\Z)', document, re.M | re.S)
    if not section:
        raise SystemExit('missing varint writer requirements')
    return section[0]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--architecture', choices=PROFILES, default='arm64')
    for name in ('candidate', 'trusted'):
        parser.add_argument('--' + name, type=lambda p: Path(p).resolve(), required=True)
    for name in ('commit', 'revision'):
        parser.add_argument('--' + name, required=True)
    args = parser.parse_args()
    architecture, callee_names = PROFILES[args.architecture]
    module = f'VarintPut{architecture}'
    proof = f'Equal.{module}'
    expected = f'Requirements.{module}'
    namespace = f'Libp2p.VarintPut.{architecture}'
    theorem = f'{namespace}.equal'
    requirements = f'{namespace}.requirements'
    callees = [f'{namespace}.{name}' for name in callee_names]
    for repo, rev in ((args.candidate, args.commit), (args.trusted, args.revision)):
        if not re.fullmatch(r'[0-9a-f]{40}', rev) or git(repo, 'rev-parse', 'HEAD') != rev:
            raise SystemExit(f'wrong recorded revision in {repo}')
    if args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
        raise SystemExit('expected checkout must be separate')
    if Path(__file__).resolve() != args.trusted / 'tests/verify/varint_put_arm64_pinned.py':
        raise SystemExit('run the verifier from the pinned checkout')
    if git(args.trusted, 'status', '--porcelain', '--untracked-files=all'):
        raise SystemExit('expected checkout must be clean')
    run('git', '-C', str(args.candidate), 'diff', '--quiet', args.revision, args.commit, '--', *FIXED, f'lean/Requirements/{module}.lean')
    if requirements_text(args.candidate, args.revision) != requirements_text(args.candidate, args.commit):
        raise SystemExit('function requirements differ from the immutable checkpoint')
    if (args.trusted / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.29.1':
        raise SystemExit('unexpected pinned toolchain')
    lean = Path(shutil.which('lean')).resolve()
    if not output(str(lean), '--version').startswith('Lean (version 4.29.1,'):
        raise SystemExit('unexpected Lean binary')

    run('lake', 'build', expected, cwd=args.trusted)
    pinned_path = output('lake', 'env', 'printenv', 'LEAN_PATH', cwd=args.trusted)
    image = output('docker', 'build', '--quiet', str(args.trusted / 'platform/linux')).splitlines()[-1]
    if not re.fullmatch(r'sha256:[0-9a-f]{64}', image):
        raise SystemExit('unexpected sandbox image identity')
    with tempfile.TemporaryDirectory(prefix='varint-put-equal-') as temp:
        root = Path(temp)
        source = root / f'Equal/{module}.lean'
        source.parent.mkdir()
        source.write_text(git(args.candidate, 'show', f'{args.commit}:lean/Equal/{module}.lean') + '\n')
        sandbox = [
            'docker', 'run', '--rm', '--network', 'none', '--read-only', '--tmpfs', '/tmp:mode=1777',
            '--user', f'{os.getuid()}:{os.getgid()}', '--cap-drop', 'ALL',
            '--security-opt', 'no-new-privileges', '--workdir', str(root), '-v', f'{root}:{root}:rw',
            '-v', f'{args.trusted}:{args.trusted}:ro',
            '-v', f'{lean.parent.parent}:{lean.parent.parent}:ro', image,
            'env', f'LEAN_PATH={root}:{pinned_path}', f'PATH={lean.parent}:/usr/bin:/bin',
            str(lean), '--tstack=400000',
        ]
        run(*sandbox, '-DwarningAsError=true', '-R', str(root), '-o', str(source.with_suffix('.olean')), str(source))
        tools = args.trusted / 'tests/verify/lean'
        audited = output(*sandbox, '--run', str(tools / 'CheckARM64Equal.lean'), proof, expected,
                         theorem, requirements, 'Libp2p.VarintPut.machineBytes_eq_reference', *callees)
        semantic_sources = []
        for name in re.findall(r'^DEPENDENCY ([A-Za-z0-9_.]+)$', audited, re.M):
            if name != proof and name.split('.')[0] in ('Proofs', 'Requirements', 'Models', 'Reference', 'Equal'):
                path = Path('lean') / Path(*name.split('.')).with_suffix('.lean')
                if not (args.trusted / path).is_file():
                    raise SystemExit(f'unregistered semantic source {path}')
                semantic_sources.append(str(path))
        if not semantic_sources:
            raise SystemExit('expected semantic dependency closure missing')
        run('git', '-C', str(args.candidate), 'diff', '--quiet', args.revision, args.commit, '--', *semantic_sources)
        print(next(line for line in audited.splitlines() if line.startswith('AXIOMS PASS ')), flush=True)
        run(*sandbox, '--run', str(tools / 'ReplayEqual.lean'), proof, theorem)
        exported = bytes(json.loads(output(*sandbox, '--run', str(tools / f'Export{module}Image.lean'))))
        artifact_model = runpy.run_path(str(args.trusted / 'tests/verify/varint_put_linked_image.py'))
        if exported != artifact_model['expected_image'](args.architecture):
            raise SystemExit('pinned baseline image differs from the linked-artifact verifier')
        print(json.dumps({'candidate': args.commit, 'expected': args.revision, 'theorem': theorem,
                          'lean': '4.29.1', 'image_bytes': len(exported)}), flush=True)


if __name__ == '__main__':
    main()
