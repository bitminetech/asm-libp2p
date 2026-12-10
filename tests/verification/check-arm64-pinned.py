#!/usr/bin/env python3
"""Check a candidate ARM64 baseline against a separate pinned checkout.

This checks formal proof identity and axioms; linked-artifact receipts are separate.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument('--candidate', type=lambda p: Path(p).resolve(), required=True)
parser.add_argument('--commit', required=True)
parser.add_argument('--trusted', type=lambda p: Path(p).resolve(), required=True)
parser.add_argument('--revision', required=True)
args = parser.parse_args()

def run(command, **kwargs):
    return subprocess.run(command, check=True, text=True, **kwargs)

def git(repo, *command):
    return subprocess.check_output(['git', '-C', str(repo), *command], text=True).strip()

for repo, revision in ((args.candidate, args.commit), (args.trusted, args.revision)):
    if not re.fullmatch(r'[0-9a-f]{40}', revision) or git(repo, 'rev-parse', 'HEAD') != revision:
        raise SystemExit(f'{repo}: wrong recorded revision')
if args.trusted == args.candidate or args.trusted.is_relative_to(args.candidate):
    raise SystemExit('expected checkout must be separate')
if Path(__file__).resolve() != args.trusted / 'tests/verification/check-arm64-pinned.py':
    raise SystemExit('run the verifier from the pinned checkout')
if git(args.trusted, 'status', '--porcelain', '--untracked-files=all'):
    raise SystemExit('expected checkout must be clean')
fixed = ['.gitmodules', 'lean/Imports', 'lean/Models/SailPlatform', 'lean-toolchain',
         'lakefile.toml', 'lake-manifest.json', 'platform/linux',
         'tests/verification/check-arm64-pinned.py', 'tests/verification/lean',
         'tests/verification/check-linked-images.py', 'tests/verification/object-images.json',
         '.github/workflows/lean-preliminary.yml', '.github/workflows/preliminary-pinned.yml', '.github/workflows/ci.yml']
run(['git', '-C', str(args.candidate), 'diff', '--quiet', args.revision, args.commit, '--', *fixed])
def function_section(revision):
    document = git(args.candidate, 'show', f'{revision}:docs/reference/peer-ids.md')
    match = re.search(r'^## Function `libp2p_varint_len`\n.*?(?=^## Function `|\Z)', document, re.M | re.S)
    if not match:
        raise SystemExit('missing varint length requirements')
    return match.group(0)
if function_section(args.revision) != function_section(args.commit):
    raise SystemExit('varint length requirements differ from the pinned checkpoint')
if (args.trusted / 'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.29.1':
    raise SystemExit('unexpected toolchain')
run(['lake', 'build', 'Requirements.VarintLengthARM64Equal'], cwd=args.trusted)
lean_path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=args.trusted, text=True).strip()
lean = Path(shutil.which('lean')).resolve()
version = subprocess.check_output([str(lean), '--version'], text=True)
if not version.startswith('Lean (version 4.29.1,'):
    raise SystemExit('unexpected Lean binary')
image = subprocess.check_output(['docker', 'build', '--quiet', str(args.trusted / 'platform/linux')], text=True).strip().splitlines()[-1]
if not re.fullmatch(r'sha256:[0-9a-f]{64}', image):
    raise SystemExit('unexpected sandbox image identity')
with tempfile.TemporaryDirectory(prefix='libp2p-preliminary-') as temp:
    root = Path(temp)
    source = root / 'Proofs/VarintLengthARM64.lean'
    source.parent.mkdir()
    source.write_text(git(args.candidate, 'show', f'{args.commit}:lean/Proofs/VarintLengthARM64.lean') + '\n')
    def sandbox(lean_path):
        return ['docker', 'run', '--rm', '--network', 'none', '--read-only', '--tmpfs', '/tmp:mode=1777',
                '--user', f'{os.getuid()}:{os.getgid()}', '--cap-drop', 'ALL', '--security-opt', 'no-new-privileges',
                '--workdir', str(root), '-v', f'{root}:{root}:rw', '-v', f'{args.trusted}:{args.trusted}:ro',
                '-v', f'{lean.parent.parent}:{lean.parent.parent}:ro', image, 'env', f'LEAN_PATH={lean_path}',
                f'PATH={lean.parent}:/usr/bin:/bin']
    run(sandbox(lean_path) + [str(lean), '--tstack=400000', '-DwarningAsError=true', '-R', str(root),
        '-o', str(source.with_suffix('.olean')), str(source)])
    # Lean resolves each top-level module directory in one root. Put the
    # independently compiled reference proof next to the candidate module.
    pinned = args.trusted / '.lake/build/lib/lean/Proofs/VarintLength.olean'
    for suffix in ('', '.server', '.private'):
        artifact = pinned.with_name(pinned.name + suffix)
        if artifact.is_file():
            shutil.copyfile(artifact, source.parent / artifact.name)
    # Baseline is independently pinned as well as the reference proof.
    for suffix in ('', '.server', '.private'):
        artifact = args.trusted / ('.lake/build/lib/lean/Proofs/Baseline.olean' + suffix)
        if artifact.is_file():
            shutil.copyfile(artifact, source.parent / artifact.name)
    concurrency_source = source.parent / 'VarintLengthARM64Concurrency.lean'
    concurrency_source.write_text(git(args.candidate, 'show', f'{args.commit}:lean/Proofs/VarintLengthARM64Concurrency.lean') + '\n')
    concurrency_audit = sandbox(f'{root}:{lean_path}')
    run(concurrency_audit + [str(lean), '--tstack=400000', '-DwarningAsError=true', '-R', str(root),
        '-o', str(concurrency_source.with_suffix('.olean')), str(concurrency_source)])
    equal_source = source.parent / 'VarintLengthARM64Equal.lean'
    equal_source.write_text(git(args.candidate, 'show', f'{args.commit}:lean/Proofs/VarintLengthARM64Equal.lean') + '\n')
    audit = sandbox(f'{root}:{lean_path}')
    run(audit + [str(lean), '--tstack=400000', '-DwarningAsError=true', '-R', str(root),
        '-o', str(equal_source.with_suffix('.olean')), str(equal_source)])
    exported = subprocess.check_output(audit + [str(lean), '--run',
        str(args.trusted / 'tests/verification/lean/ExportARM64Words.lean')], text=True)
    words = json.loads(exported)
    manifest = json.loads((args.trusted / 'tests/verification/object-images.json').read_text())
    artifact_words = [int(w, 16) for w in manifest['libp2p_varint_len']['arm64']['instructions'].split()]
    if words != artifact_words:
        raise SystemExit('artifact manifest differs from the pinned Lean instruction image')
    print('ARM64 MODEL-IMAGE PASS', flush=True)
    theorem = 'Libp2p.VarintLength.ARM64.equal'
    expected = 'Libp2p.VarintLength.ARM64.requirements'
    result = subprocess.check_output(audit + [str(lean), '--tstack=400000', '--run', str(args.trusted / 'tests/verification/lean/CheckARM64Equal.lean'),
        'Proofs.VarintLengthARM64Equal', 'Requirements.VarintLengthARM64Equal', theorem, expected,
        'Libp2p.VarintLength.reference_eq_lengthAux',
        'Libp2p.VarintLength.ARM64.write64_commute', 'Libp2p.VarintLength.ARM64.read64_write64_disjoint',
        'Libp2p.VarintLength.ARM64.writes_commute', 'Libp2p.VarintLength.ARM64.read64_writes_disjoint',
        'Libp2p.VarintLength.ARM64.retires_patch', 'Libp2p.VarintLength.ARM64.retires_insert_peer',
        'Libp2p.VarintLength.ARM64.retires_schedule'], text=True)
    paths = []
    for name in re.findall(r'^DEPENDENCY ([A-Za-z0-9_.]+)$', result, re.M):
        if name in ('Proofs.VarintLengthARM64', 'Proofs.VarintLengthARM64Concurrency', 'Proofs.VarintLengthARM64Equal'):
            continue
        if name.startswith('Proofs.') and name not in ('Proofs.VarintLength', 'Proofs.Baseline'):
            raise SystemExit(f'unregistered proof dependency {name}')
        if name.split('.')[0] in ('Proofs', 'Requirements', 'Models', 'Reference'):
            path = Path('lean') / Path(*name.split('.')).with_suffix('.lean')
            if not (args.trusted / path).is_file():
                raise SystemExit(f'missing pinned source {path}')
            paths.append(str(path))
    if not paths:
        raise SystemExit('empty semantic dependency closure')
    run(['git', '-C', str(args.candidate), 'diff', '--quiet', args.revision, args.commit, '--', *paths])
    print(next(line for line in result.splitlines() if line.startswith('AXIOMS PASS ')), flush=True)
    run(audit + [str(lean), '--tstack=400000', '--run', str(args.trusted / 'tests/verification/lean/ReplayPreliminary.lean'),
        'Proofs.VarintLengthARM64Equal', theorem])
print('Pinned ARM64 baseline theorem passed; artifact receipt remains required.')
