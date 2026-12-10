# Varint encoder proof status

The reference is EthLib's `Varint.encode` at commit
`1db5572e8a2fe0b0404741f619511cb9f2a496ef`. The adapter covers every 64-bit
input, including values outside the documented range of EthLib's unsigned
varint wrapper. The current proof checkpoints are preliminary and do not
register an `equal` result for any target.

The ARM64 proof uses the pinned model's memory-backed fetch, decoder and
instruction steps. The x86-64 proof uses the pinned x86 instruction semantics
and an explicit local byte decoder; that decoder's adequacy remains an open
obligation. Candidate instruction images are checked against the corresponding
build artifacts. On RISC-V, the object contains branch relocations: the image
check verifies the archive member, relocation types and targets, and the
resolved image in the linked Linux runner.

The RISC-V reachable submodel records all 18 instruction sites and their exact
encodings. `fetch_site` uses the pinned Sail fetch and `decoded_site` proves
that each reachable encoding is decoded by the pinned Sail decoder to its
recorded instruction. `retire_site` sets the next PC using the decoded width,
runs the unchanged pinned Sail instruction handler selected for that site,
and invokes the pinned `tick_pc`. The complete invocation and first-return
proofs use this selector and prove the reference memory result under the
explicit `Boundary` grants. The selector is a proof boundary: it is not a
proof of Sail's global `run_hart_active` or `try_step` dispatcher. The global
`execute` definition includes unrelated random and floating-point axioms, so
it is not included in the audited closure. No extra axiom is admitted for the
reachable proof.

The RISC-V boundary requires ordinary RAM mapping and stable read, write and
fetch grants, a non-aliasing physical output mapping, aligned word accesses,
and the stated code/output separation. The first-return result includes the entire fixed output observed through the
virtual mapping: the little-endian length, encoded bytes and zero-filled tail.
RISC-V `actual_scheduled_fixed_output` extends this result to arbitrary finite
ordinary RAM peer writes before each instruction, disjoint from the physical
code, input and full 24-byte output footprints.
ARM64 `actual_scheduled_reference` combines
the full fetched invocation and reference result with arbitrary finite peer
write schedules disjoint from the actual recorded instruction and data
footprints. Deriving those trace-specific premises from the platform contract,
observing the final concurrent output, and proving first return remain open.
Per-target independently pinned closure checks and the remaining ABI and
concurrency obligations are required before an `equal` claim.

## C QUIC interop investigation

The C QUIC `stream failed, reason 7` seen on candidate CI run
[48562845799](https://github.com/bitminetech/asm-libp2p/actions/runs/48562845799/job/149210561492)
also occurred twice with the unmodified parent `ff67754` in 20 local
asm-to-C runs. These runs used the existing `tests/interop/run.sh` harness,
`quic-v1`, the same locally built C image from test-plans
`353d23ee364d0d7336e4a8bb9a59aad03f24a429` and c-libp2p `23a6172`, an
emulated x86-64 asm node, and a native ARM64 C node. The five candidate runs
had four passes and one timeout; five reverse-direction runs passed for each
node. Repeated runs cannot establish equal reliability, but the identical
reason-7 signature predates this migration. On native x86-64 GitHub runners,
the pinned parent and candidate `16d2336` both passed the C QUIC pair:
[parent](https://github.com/bitminetech/asm-libp2p/actions/runs/48573672940/job/149249259268),
[candidate](https://github.com/bitminetech/asm-libp2p/actions/runs/48571821986/job/149242745791).
