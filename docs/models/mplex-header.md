# Mplex header model

The [reference](../../lean/Reference/MplexHeader.lean) constructs two fixed
varint records using EthLib's full-width varint encoder. The reference proves
that copying the used record prefixes produces the key and length bytes, and
that adding the payload gives the unchanged EthLib encoding for every valid
typed frame. The [source pin](../../verification/mplex-header/lean/Imports/MPLEX-PIN.md)
records the revision and source digests.

The wrapper receives two aligned buffers and calls the verified varint writer
twice. The first call uses offsets 0 and 0. The second uses offsets 8 and 24
in the input and output buffers respectively. The wrapper saves the pointers
on its own stack and leaves wire compaction to the caller.

The [ARM64](../../lean/Models/MplexHeaderARM64.lean),
[x86-64](../../lean/Models/MplexHeaderX86_64.lean), and
[RISC-V](../../lean/Models/MplexHeaderRISCV64.lean) models construct the exact instruction images from the displacement between
the wrapper and writer. The [linked image checker](../../verification/mplex-header/check-linked.py)
checks both direct call destinations, the wrapper bytes, and the previously
verified [varint writer image](varint-put.md) in each final runner. It obtains
symbol addresses and bytes through LLVM tools and uses the linker map for
macOS local symbols. The checker reconstructs both complete branch encodings
from their target symbol and requires exact wrapper byte equality. It also
independently decodes each linked instruction and verifies its destination.

The [ARM64 proof](../../lean/Proofs/MplexHeaderARM64.lean) checks the wrapper's
stack and argument operations against the pinned semantics. Its serial
composition proves the two writer entries and retirements, preservation of
the first record across the second call, restoration of the return state,
and the zero return status. The [x86-64 instruction lemmas](../../lean/Proofs/MplexHeaderX86_64.lean)
check the direct call and stack operations. The [RISC-V fetch proof](../../lean/Proofs/MplexHeaderRISCV64Fetch.lean)
binds the linked bytes and the ordinary RAM grants to the pinned Sail fetch,
decoder and instruction retirement. Each ISA proof reuses the verified
writer theorem.

The [ARM64](../../lean/Proofs/MplexHeaderARM64Equal.lean),
[x86-64](../../lean/Proofs/MplexHeaderX86_64Equal.lean), and
[RISC-V](../../lean/Proofs/MplexHeaderRISCV64Equal.lean) baselines bind each
architectural execution to all 48 reference bytes and the zero status.
Bounds are 140, 181, and 147 modeled instructions, respectively, including
both writer calls. Each wrapper uses at most 32 bytes of private stack.
The `placement_equal` theorems quantify over every displacement for which
both calls encode exactly. ARM64 requires signed 26-bit word offsets.
RISC-V requires signed 21-bit byte offsets divisible by two. x86-64
requires signed 32-bit offsets from the respective return PCs and requires
both those PCs to fall outside the writer's instruction starts. The original
`equal` theorems specialize the common proof at the original displacements
for the fixed protobuf adapters.
The concurrency theorems admit any finite batch of permitted disjoint peer
writes before each instruction. They preserve the results, return state,
and memory frame relative to the same peer writes applied to the initial
state. ARM64 and x86-64 report code and data footprints. RISC-V reports the
Sail fetch/retire sequence and uses mapped RAM grants for the stack and
writer data operations.

The assembly call sites establish the buffer layouts with fixed stack
allocations and fixed offsets. The isolated proof assumes the caller has
reserved those extents and kept them live and disjoint through return.
The platform boundary must supply normal instruction execution and permitted
ordinary RAM accesses. On RISC-V the boundary additionally supplies stable
user-mode translation, ordinary mapped RAM grants, and enabled compressed
instructions. It excludes page-table changes, non-RAM memory operations,
and faults in the admitted accesses. There are no OS actions, callbacks,
or outstanding memory operations. Peer writes are admitted only outside the
live code, data, and private stack backing. The caller is responsible for
protecting those extents and the public invocation metadata. The timing
profiles cover the modeled instruction classes and public path and address
choices under the declared user-memory profiles.

The [pinned checker](../../verification/mplex-header/check.py) compiles the
reviewed statements, ISA dependencies and unmodified EthLib source from a
separate immutable checkout. It checks the candidate theorem types, audits
the axiom closure, and replays the proofs through a fresh Lean 4.29.1 kernel.
Lean exports the original wrapper images, the call sites and the
independently verified writer images. The pinned check audits both the
fixed and placement-quantified theorem and checks the expected import
closure independently of the candidate proof.
The [target workflow](../../.github/workflows/mplex-header-equal.yml) checks
both writer destinations and both instruction images against each final
runner, records the runner hash, and runs the Mplex scenarios on that runner.
Direct buffer and padding vectors also run for the three Linux ISAs.

The trust boundary includes the pinned ISA models, Lean kernel, repository
toolchain, compiler, assembler and linker, LLVM symbol and byte extraction,
and the target loader and processor. The loader must place the checked
wrapper and writer at their recorded relative distance without changing the
checked bytes or redirecting either direct call. The registration records
the exact candidate, expected closure, target profile, theorem, and runner
identity in each hosted receipt.
