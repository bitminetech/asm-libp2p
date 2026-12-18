# Peer ID from a serialized public key

## Source

The [original QUIC requirements](https://github.com/bitminetech/asm-libp2p/blob/2fb87a9bb9408595c60c3c4a7ba7c644f18dcc63/docs/reference/quic.md#function-libp2p_peer_id_proto) specify the identity and SHA-256 multihashes. The [reference](../../lean/Reference/PeerIdProto.lean) applies [EthLib varints](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Networking/Encoding/Varint.lean) to both fields. The [reference proof](../../lean/Proofs/PeerIdProtoReference.lean) establishes the one-byte encodings and relates the [pinned SHA-256](../../verification/sha256/PROVENANCE.md) to the EthLib FIPS specification. The [result proof](../../lean/Proofs/PeerIdProtoResult.lean) relates each used wire byte to the reference.

## Assumptions

The [ARM64](../../lean/Models/PeerIdProtoARM64Entry.lean), [x86-64](../../lean/Models/PeerIdProtoX86_64Entry.lean) and [RISC-V](../../lean/Models/PeerIdProtoRISCV64Entry.lean) entries specify stack, alignment, code placement, buffer extents and permissions. The caller excludes interference, including through aliases and callbacks. Its own proof must establish those entries. The QUIC connection handler prepares the ByteList, clears the first 48 payload bytes before copying the key, then copies only the used ID bytes to the connection. The proof covers lengths from zero through 128 and does not validate the key or the handshake.

The serialized public key, length, pointers, code locations, return address, peer ID and success status are public. The inline branch copies six complete words to private storage. Only the declared multihash may be disclosed. Other input room, unused bytes of the output and stack temporaries must stay private. Callers control preparation, invocation and subsequent disclosure. Timing covers scalar instructions, branches and memory addresses under the pinned execution models. Speculative execution, physical leakage and system scheduling are outside the claim.

The [linked checker](../../verification/peer-id-proto/check-linked.py) compares the complete wrapper and SHA-256 including constants, validates direct relocations, checks the QUIC argument setup and consumption, and checks the vector bridge. It trusts the platform maps, symbol tools and disassembler. The loader must preserve the checked relative layout and forbid interposition and unmodeled veneers. The core uses the same convention across operating systems for each ISA. ARM64 uses the imported scalar model, x86-64 uses System V with canonical addresses and RISC-V uses the pinned Sail scalar board with ordinary RAM and compressed instructions.

## Bounds

| ISA | Inline instructions | Hash path excluding SHA-256 | SHA-256 instruction bound for n bytes | Total stack in bytes |
|---|---:|---:|---|---:|
| ARM64 | 17 | 11 | `512 + 4000 * ((n + 8) / 64 + 1)` with integer division | 432 |
| x86-64 | 22 | 10 | `Crypto.X86_64.callSteps n` | 528 |
| RISC-V | 24 | 15 | `Crypto.RISCV64.callSteps n` | 496 |

The two paths rejoin at the epilogue. SHA-256 receives a separate, aligned digest region at offset 8 from the output base. The proofs establish that the multihash prefix survives the call and that the original return state is restored.

The [Lean vectors](../../verification/peer-id-proto/ReferenceVectors.lean) check eight patterns at every supported length. The [native harness](../../verification/peer-id-proto/vectors.c) repeats every case in both buffer orders and checks the status, prefix, result, input and surrounding bytes.
