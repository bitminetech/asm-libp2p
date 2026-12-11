# Topic record index model

`libp2p_topic_idx` inverts the topic table lookup. It takes a readable State and an aligned little-endian u64 state-relative record offset, writes an aligned little-endian u64 index and returns status zero. The State fields at bytes 1344 and 1352 and the 456-byte record stride follow the repository State requirements at revision `76c028f6b46441f40b67a24ce092ee90fd0fd83a`. [Function contract](../reference/gossipsub.md#function-libp2p_topic_idx) · [Natural-number reference](../../lean/Reference/TopicIdx.lean) · [State requirements](../reference/node.md)

The offset must name the first byte of one of at most 4096 topic records, with the entire table inside the independently readable State value. All twelve original callers construct that offset by subtracting the State base from a record pointer and pass private aligned words for the input and output. The leaf reads the start field and the input word. The record bytes, flags and count do not enter the machine calculation.

Multiplying the offset minus the start by `0x2e08fb824` and extracting bits 5–36 computes the mathematical index. The stride times that constant equals 32 modulo 2³⁷, and every legal index fits the resulting 32 bits. The upper half of the u64 output is zero. [Arithmetic proof](../../lean/Proofs/TopicIdxReference.lean)

| ISA | Retired instructions | Existing return storage | Proof |
|---|---:|---|---|
| ARM64 | 11 | Link register | [Expected](../../lean/Requirements/TopicIdxARM64Equal.lean), [equal](../../lean/Proofs/TopicIdxARM64Equal.lean) |
| x86-64 | 9 | Eight-byte return word | [Expected](../../lean/Requirements/TopicIdxX86_64Equal.lean), [equal](../../lean/Proofs/TopicIdxX86_64Equal.lean) |
| RISC-V | 13 | Link register | [Expected](../../lean/Requirements/TopicIdxRISCV64Equal.lean), [equal](../../lean/Proofs/TopicIdxRISCV64Equal.lean) |

The machine models prove the fetched instruction trace, status and ABI preservation, exact result and memory footprint, termination, and absence of subordinate calls and OS effects. The only observed data addresses depend on public call placement. The concurrency proof admits arbitrary finite schedules of peer byte writes with disjoint ownership and the modeled permissions. RISC-V protects the physical backing of the State, code, argument words and return landing bytes. The timing claim covers architectural traces and excludes operand-dependent division. Physical multiply latency, caches and speculation depend on the processor.

Verification uses Lean 4.29.1 and the pinned ISA dependencies shared with TopicAt. ARM64 verifies fetched words and x86-64 checks the scoped decoder against independent LLVM decoding. RISC-V verifies mixed-width instruction fetch, Sail decoding and compressed expansion in ordinary Linux user RAM with M and Zca enabled and Zicfilp disabled. The executable mapping includes two bytes beyond the 38-byte RISC-V leaf for the conservative aligned fetch. [Shared model pins](topic-at.md)

The verifier checks the independently pinned statements and source closure, audits supported axioms and replays the proofs in a fresh kernel. The linked checker covers the exact leaf and all twelve resolved caller frames on each target. Direct vectors exercise the first, interior and highest legal index, compare State byte-for-byte and check output canaries. [Verifier](../../verification/topic-idx/check.py) · [Linked checker](../../tests/verify/topic_idx_linked_image.py) · [Vectors](../../tests/runner/topic-idx.c) · [Runtime receipts](../../.github/workflows/topic-idx-equal.yml)
