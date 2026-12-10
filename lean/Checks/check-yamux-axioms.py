#!/usr/bin/env python3
"""Audit the registered Yamux baseline and the supporting proof axioms."""
import re
import subprocess
import sys

expected = {
    'Libp2p.YamuxHeader.frame_encode_words',
    *(f'Libp2p.YamuxHeader.{isa}.equal' for isa in ("ARM64", "RISCV64", "X86_64")),
    *(f'Libp2p.YamuxHeader.ARM64.{name}' for name in (
        'invocation_concurrent_refines', 'executeCall_ambient', 'callTrace_public', 'instructions_timingSafe', 'invocation_disjoint_schedule', 'trace_eq', 'invocation_refines', 'executeCall_preserves_register', 'executeCall_auxiliary_state')),
    *(f'Libp2p.YamuxHeader.X86_64.{name}' for name in (
        'instructions_timingAllowed', 'fixed_retirement_count', 'invocation_concurrent_refines', 'invocation_one_peer_refines', 'candidate_data_addresses_public', 'public_instruction_addresses', 'every_live_invocation_refines', 'live_invocation_frame', 'live_invocation_refines', 'indexed_invocation_refines_disjoint', 'indexed_callee_saved', 'indexed_memory_frame')),
    *(f'Libp2p.YamuxHeader.RISCV64.{name}' for name in (
        'interleaving_first_return', 'instructions_timingAllowed', 'fixed_retirement_count', 'invocation_concurrent_refines', 'invocation_one_peer_refines', 'load_0_peer', 'shift_6_peer', 'store_22_peer', 'return_peer', 'invocation_refines', 'expectedBytes_eq_reference', 'decode_image_profile', 'fetch_site', 'return_fetched', 'input_vmem_from_RAM_10',
        'load_from_RAM_0', 'output_vmem_from_RAM', 'store_from_RAM_22')),
}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
run = subprocess.run(['lake', 'env', 'lean', 'lean/Checks/YamuxHeaderAxioms.lean'],
                     text=True, capture_output=True, check=True)
print(run.stdout, end='')
if run.stderr:
    print(run.stderr, file=sys.stderr, end='')
seen = set()
for line in run.stdout.replace("\n ", " ").splitlines():
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if not match or match.group(1) not in expected or match.group(1) in seen:
        raise SystemExit(f'unexpected axiom-audit output: {line}')
    seen.add(match.group(1))
    axioms = set(match.group(2).split(', ')) if match.group(2) else set()
    if axioms - allowed:
        raise SystemExit(f'unapproved axioms: {axioms - allowed}')
if seen != expected:
    raise SystemExit(f'missing axiom results: {expected - seen}')
