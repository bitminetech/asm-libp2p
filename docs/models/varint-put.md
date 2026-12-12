# Varint encoder proof status

The reference is EthLib's `Varint.encode` at commit
`1db5572e8a2fe0b0404741f619511cb9f2a496ef`. The adapter covers every 64-bit
input, including values outside the documented range of EthLib's unsigned
varint wrapper. The `equal` baselines cover the seven built targets through the three ISA models below.

The ARM64 proof uses the pinned model's memory-backed fetch, decoder and
instruction steps. The x86-64 proof uses the pinned x86 instruction semantics
and an explicit leaf decoder. Lean checks the decoded image and every instruction
extent. LLVM independently checks the operand forms, widths and branch targets
of all 19 instructions in each linked x86-64 artifact. On RISC-V, the object contains branch relocations: the image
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
ARM64 `actual_first_return_output` proves first return under arbitrary finite
peer writes disjoint from the full public code, input and output extents.
It observes all 24 output bytes against the reference memory and preserves SP
and every general-purpose register except x0, x2 and x3.
The ARM64 [expected baseline](../../lean/Requirements/VarintPutARM64.lean)
binds the same entry contract, reference, 15 instruction words and retirement
model to the reference, memory, ABI, termination, concurrency, confidentiality,
timing and effects claims. All three ARM64 targets use the same byte image and
AAPCS64 leaf convention. The public trace includes instruction addresses and
data-access addresses and widths. The timing scope is the stated ISA
instruction model. Cache, speculation and caller invocation timing are
outside that model.

The loader boundary requires the audited image at the mapped entry address
with four-byte instruction alignment and executable permissions. The routine
is local to `libp2p.o`, uses relative in-image branch targets, and returns via
the caller's aligned link register outside the image. The caller establishes
ordinary memory permissions and lifetime for the two independent extents.
The archive checks reject ARM64 object relocations within the image. The
[linked-image checker](../../tests/verify/varint_put_linked_image.py) records
the mapped entry, image digest and exact runner digest. macOS uses the linker
map to locate the local archive member. The extraction trust inventory is
LLVM `llvm-ar`, `llvm-nm`, `llvm-objdump` and the native macOS linker map,
plus the pinned build scripts and toolchains.

The [pinned workflow](../../.github/workflows/varint-put-arm64-equal.yml)
uses a separate immutable checkout for the statement and semantic dependencies,
checks the candidate theorem's type, audits transitive axioms, replays the
closure in a fresh kernel and checks the actual linked writer in all seven
runners. The [Results workflow](../../.github/workflows/ci.yml) replays that
check against the runners from the same CI run. Each ISA's proof tick requires
all of its supported operating systems to match the pinned image and recorded
runner digests. The x86-64 model checks the first return through the caller's stack
slot. Its public trace includes instruction and data addresses and widths.
Finite peer writes may interleave before each instruction when disjoint from
the image, both buffers and the return slot. The proof checks the complete
output and frames peer-only memory outside the output.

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
