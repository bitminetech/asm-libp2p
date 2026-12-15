# DER integer reading

## Source

The [requirements](../reference/peer-ids.md#function-libp2p_der_get) define the bounds descriptor and publication rules. The [canonical prefix predicate](../../lean/Requirements/DerGet.lean) compares the consumed bytes with the [EthLib integer reference](../../lean/Reference/DerInt.lean).

The local assembly and proofs adapt [asm-quic’s integer reader](https://github.com/bitminetech/asm-quic/tree/4867d11d8dc5204e140325bfa05747e41cba87b1) under the shared MIT license. The [baseline requirements](../../lean/Requirements/DerGetBaseline.lean) apply to the complete [ARM64](../../lean/Models/DerGetARM64.lean), [x86-64](../../lean/Models/DerGetX86_64.lean) and [RISC-V](../../lean/Models/DerGetRISCV64.lean) images. The [artifact checker](../../verification/der-get/check-linked.py) checks both calls, their argument setup, continuations and the direct vector trampoline.

## Assumptions

- The loader preserves the checked image and direct relative calls under the [load mapping](../../lean/Models/DerIntContract.lean). The caller supplies valid core ABI entry, return and stack conditions.
- The caller supplies the independently established extents, permissions and alignment. It keeps both inputs stable, controls the exclusive output regions and prevents interference with those regions, the code and return storage. Concurrent invocations may share read-only data.
- RISC-V runs in user mode with stable ordinary RAM, valid fetch granules and the [stated register and address translation profile](../../lean/Requirements/DerGetRISCV64Baseline.lean). Writable memory has no physical aliases.
- All input bytes, lengths and addresses are public. Instruction timing depends on the modeled trace. The caller controls invocation timing and release of the outcome.
- Trust includes the pinned ISA semantics, the kernel, LLVM disassembly and symbol tools, link maps and byte extraction and comparison.
