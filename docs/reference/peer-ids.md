# Peer IDs and encodings

Varints, protobuf, keys and peer IDs.

## Contents

### Functions

- [`libp2p_varint_put`](#function-libp2p_varint_put): writes an unsigned varint.
- [`libp2p_varint_len`](#function-libp2p_varint_len): gives the bytes of a varint.
- [`libp2p_varint_get`](#function-libp2p_varint_get): reads an unsigned varint.
- [`libp2p_pb_next`](#function-libp2p_pb_next): reads one protobuf field.
- [`libp2p_pb_bytes`](#function-libp2p_pb_bytes): writes a bytes field.
- [`libp2p_pb_varint`](#function-libp2p_pb_varint): writes a varint field.
- [`libp2p_pb_size`](#function-libp2p_pb_size): gives the bytes of a bytes field.
- [`libp2p_key_proto`](#function-libp2p_key_proto): writes a PublicKey protobuf.
- [`libp2p_peer_id`](#function-libp2p_peer_id): writes a peer ID.
- [`libp2p_der_int`](#function-libp2p_der_int): writes a DER INTEGER.
- [`libp2p_der_encode`](#function-libp2p_der_encode): writes a DER ECDSA signature.
- [`libp2p_der_get`](#function-libp2p_der_get): reads a DER INTEGER.
- [`libp2p_der_decode`](#function-libp2p_der_decode): reads a DER ECDSA signature.

## Spec

- Document: [peer-ids/peer-ids.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/peer-ids/peer-ids.md), libp2p/specs at commit c750236; and [unsigned-varint](https://github.com/multiformats/unsigned-varint/blob/dd184f1ce89c81808503bb719b5fcb13844d08f3/README.md), multiformats/unsigned-varint at commit dd184f1.
- Section: Keys (the PublicKey protobuf), Peer Ids (the identity multihash of keys of 42 bytes or less), the unsigned varint; and the minimal protobuf and DER encodings these use.

## Function `libp2p_varint_put`

Writes an unsigned varint to a fixed-size portable output.

### Signature

```
libp2p_varint_put(value*, encoded*) -> status
```

### Arguments and outputs

| Name | Role | Accessible extent | Layout |
|---|---|---|---|
| `value` | input | 8 bytes | little-endian u64 |
| `encoded` | output | 24 bytes | little-endian u64 length, followed by 16 bytes |

The first `length` bytes of the byte field are the encoding; all remaining
bytes are zero. Length is between 1 and 10 inclusive.

### Caller must

- Supply independently accessible, 8-byte aligned input and output buffers of
  the declared fixed extents. Output is exclusively writable and disjoint from
  input, executable code, constants, the callee stack and return address.
- Preserve the return address and satisfy the core calling convention. On
  x86-64 the entry stack contains a readable return address.
- Treat `value`, both buffer addresses and the encoded length as public:
  loop count, branches and written addresses depend on them. The caller owns
  confidentiality of preparation, invocation timing and use of the result.

### Function does

- Returns status 0 and writes 7 bits in each byte, lowest group first, with
  the top bit set on every byte but the last.
- Writes the length and zeroes all unused bytes of the fixed output. Prior
  output contents do not affect the result.

### Function never

- Reads or writes outside the declared buffers and return-address stack access.
- Makes an OS call, retains a buffer or initiates any later access to it.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_varint_put`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `value`, then output `encoded`.

### Reference and verification status

The byte reference is [`Varint.encode`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Networking/Encoding/Varint.lean),
which covers all 64-bit values. EthLib's
[`Uvarint.encode`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Networking/Encoding/Uvarint.lean)
uses that encoder; its documented unsigned-varint domain is below 2^63,
whereas this helper also accepts values needing a tenth byte. The
[adapter](../../lean/Reference/VarintPut.lean) proves equality to that encoder.
Proof ID `equal` is registered for the following ISA baselines.

| ISA | Targets | Expected statement | Theorem |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [x86-64](../../lean/Requirements/VarintPutX86_64.lean) | `Libp2p.VarintPut.X86_64.equal` |
| Armv8.0-A | Linux, Windows, macOS | [ARM64](../../lean/Requirements/VarintPutARM64.lean) | `Libp2p.VarintPut.ARM64.equal` |
| RISC-V RV64GC | Linux | [RISC-V](../../lean/Requirements/VarintPutRISCV64.lean) | `Libp2p.VarintPut.RISCV64.equal` |

Each verification receipt identifies the immutable expected revision, candidate
proof and linked runner image.
See [the model and loader boundary](../models/varint-put.md).

## Function `libp2p_varint_len`

Gives the bytes of the varint of a value.

### Signature

```
libp2p_varint_len(value*, bytes*) -> status
```

### Arguments

| Name | Role | Type | Accessible extent |
|---|---|---|---|
| `value` | input | u64 | 8 bytes |
| `bytes` | output | u64 | 8 bytes |

Both values use the portable little-endian format.

### Caller must

- Supply valid 8-byte-aligned input and output buffers of the declared extents.
- Keep the output disjoint from the input, code and the callee's stack.
- Treat `value` as public: the number of loop iterations reveals its encoded length.
- Keep input bytes stable until return. Concurrent calls may share read-only inputs; their writable extents must be disjoint from other calls' code, inputs and outputs.

### Function does

- Writes 1 for a value below 128, and 1 more for each further 7 bits, including all u64 values.
- Returns status 0.

### Function never

- Writes outside `bytes` or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_varint_len`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `value`, `bytes`.

### Reference

The length of [EthLib's protobuf varint encoder](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Networking/Encoding/Varint.lean) applies to all u64 values. [Lean adapter](../../lean/Reference/VarintLength.lean).

### Verification

The ARM64 `equal` candidate is registered against the [expected baseline statement](../../lean/Requirements/VarintLengthARM64Equal.lean) and [theorem](../../lean/Proofs/VarintLengthARM64Equal.lean); it is not marked verified until its independent pinned, kernel and final-artifact checks pass for all supported ARM64 OS builds. The instruction image is shared by Linux AArch64, Windows ARM64 and macOS arm64; each linked runner is checked separately. The trusted loader must map those exact executable bytes at the recorded load address without introducing a veneer or changing binding. The trust inventory includes the pinned ISA decoder, Lean kernel, C/assembly toolchains and linkers, the build image, LLVM objdump/nm (or the macOS linker map), and the artifact-comparison scripts. The external caller establishes the eight-byte extents, alignment and ownership, a 16-byte-aligned stack, a non-wrapping code image and a return address outside that image. On ARM64 no stack bytes or native resources are borrowed by this leaf.

The x86-64 candidate is registered against the [expected baseline statement](../../lean/Requirements/VarintLengthX86_64Equal.lean) and [theorem](../../lean/Proofs/VarintLengthX86_64Equal.lean), subject to its own independent pinned, kernel and linked-artifact checks. The x86 leaf reads the caller return word from the stack; the caller owns that readable eight-byte extent and keeps it disjoint from the output, and peer stores avoid it. The pinned x86 model uses total memory, so readable and writable extents and the ordinary process mapping are caller and loader obligations. Its instruction decoder is an explicit leaf-specific byte decoder, with the encoding and instruction forms checked against the linked artifacts and pinned toolchain. Undefined arithmetic flag choices use the model's internal oracle; general and vector register frames exclude that proof-model bookkeeping state.

The Linux RISC-V candidate is registered against its [expected baseline statement](../../lean/Requirements/VarintLengthRISCV64Equal.lean) and [theorem](../../lean/Proofs/VarintLengthRISCV64Equal.lean), subject to independent pinned, kernel and linked-artifact checks. Its reachable execution model uses the unchanged pinned Sail decoder and instruction handlers with a leaf-specific dispatcher; correspondence of that selector to the monolithic Sail dispatcher is a trusted model boundary. The caller and operating system provide stable ordinary-RAM translation, permissions and processor profile, including the 32-byte executable fetch extent, and preserve translation metadata during concurrent calls. The eight-byte buffers are aligned and their physical backing is disjoint; the return address is aligned and outside the instruction sites. Peer stores use ordinary RAM and avoid the physical code, input and output footprints.

The value and buffer addresses are public; unrelated memory and machine resources may be secret. The output length, zero status and instruction/data-address trace are permitted disclosures. Callers are responsible for confidentiality of preparation, invocation timing and use of the result. Under the target timing model, the decoded integer, branch, load, store and return instruction forms are assumed not to have operand-value-dependent latency; this architectural claim excludes cache, speculative and other physical side channels. Concurrent peer stores may occur at any instruction boundary when they avoid the image, input and output footprints; read-only sharing is allowed. Scheduling must eventually resume the calling thread. The function makes no native or OS calls, allocates no resources and retains no buffers.

## Function `libp2p_varint_get`

Reads a protobuf-compatible unsigned varint with a value below 2^63.

### Signature

```
libp2p_varint_get(prefix, extents, result) -> status
```

### Arguments

| Name | Role | Layout |
|---|---|---|
| `prefix` | input | First `staged` bytes of the original input |
| `extents` | input | 16 bytes with little-endian u64 words `staged` at offset 0 and `original` at offset 8 |
| `result` | output | 16 bytes with little-endian u64 words `value` at offset 0 and `bytes` at offset 8 |

### Caller must

- Establish each buffer's accessible extent independently of the encoded words. Align the three buffers to eight bytes and give the function exclusive ownership of the result for the duration of the call. Keep the result disjoint from the inputs, executable image and return state.
- Provide a staged extent of `min(10, original)` and copy exactly that prefix from an accessible original slice. An empty original slice has a zero staged extent.
- Provide ordinary user-mode memory and the target ABI's entry stack and return state. The x86-64 return word is readable and separate from the result.

### Function does

- Returns status zero and writes both result words. A complete value has a byte count from 1 through 10, including accepted non-minimal encodings.
- Writes zero for both words on an incomplete prefix. A tenth byte of `0x80` or `0x81` counts as incomplete only when the original input ends there.
- Writes zero value and `NONE` byte count (all ones) on malformed input. This includes a terminal tenth byte above zero, a tenth continuation whose payload exceeds one, and a continuation at byte ten when more input exists.
- Reads the two descriptor words, then at most ten prefix bytes in order within the staged extent. The first terminating byte ends the read sequence. The original extent decides the ten-byte continuation case.

### Function never

- Reads beyond the staged prefix, writes outside the two result words or retains any argument buffer.
- Calls another function, acquires a resource or issues an operating-system action.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- The function makes no calls and retains no buffers.

### ABI

- Role: L0.
- Symbol: `libp2p_varint_get`, local to its object.
- The three pointer arguments and status use the register convention in ARCHITECTURE.md section 6.
- The input bytes, extents and addresses are public. Peer writes must avoid the executable image, input, output and return footprints. Peers may share reads of input buffers.

### Verification

- `equal` on Linux, macOS and Windows x86-64 uses the [expected x86-64 statement](../../lean/Requirements/VarintGetX86_64Equal.lean).
- `equal` on Linux, macOS and Windows ARM64 uses the [expected ARM64 statement](../../lean/Requirements/VarintGetARM64Equal.lean).
- `equal` on Linux RISC-V uses the [expected RISC-V statement](../../lean/Requirements/VarintGetRISCV64Equal.lean).

The [model and trust inventory](../models/varint-get.md) specifies the artifact identity, architectural timing and user-memory profiles.

## Function `libp2p_pb_next`

Reads a protobuf field from the start of an unvalidated byte slice.

### Signature

```
libp2p_pb_next(source, transfer) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `source` | input | Aligned bytes with an independently established extent of at least `offset + count` bytes |
| `transfer` | state | Six consecutive little-endian u64 words, 48 bytes |

At entry the first two words are the byte offset and available byte count. The offset ranges from zero to seven. The remaining words may contain any values. On return the six words hold `found`, field number, wire type, value, length and next position, in order. Positions are byte offsets relative to the start of the slice at `source + offset`.

### Returns

- Status zero on every valid call, including malformed input.

### Caller must

- Supply both arguments at eight-byte aligned addresses with accessible extents that fit without wrapping. Establish the slice bounds independently of its contents.
- Give the reader exclusive read and write access to the transfer record. Keep it disjoint from the input, code, constants, stack and return address.
- Meet the core ABI and supply a valid executable return address outside the function. On x86-64 the return slot must be readable.
- Treat the addresses, count, offset and input bytes as public for the execution trace.

### Function does

- Returns `found = 1` for a field with a positive field number. The next position is the first byte after the field.
- For wire type 0, returns a varint value below 2^63. For types 1 and 5, returns a little-endian 64-bit or 32-bit value. The length is zero for each scalar.
- For type 2, returns the start and length of the byte slice in the value and length words.
- Returns `found = 0` for an empty input and `found = NONE` for field zero, another wire type, an invalid varint or a field that runs past the input. Clears all five other words in both cases.
- Accepts nonminimal encodings within the varint reader’s range. Only zero may end a ten-byte varint.

### Function never

- Changes the source, reads outside the slice, retains a pointer or makes an OS call.

### Effects

- Replaces the six transfer words. The caller decides how to handle an invalid field.

### Limits

- Uses eight stack bytes on x86-64 for the return address and none on ARM64 or RISC-V.
- Reads at most 20 bytes and retires at most 568 instructions. A length-delimited field requires reading only its key and length.

### ABI

- Role: L0.
- Symbol: `libp2p_pb_next`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `source`, `transfer`.

### Reference

- The [field reader](../../lean/Reference/PbNext.lean) uses the [EthLib varint adapter](../../lean/Reference/VarintGet.lean) and EthLib byte readers. See the [model and checks](../models/pb-next.md).

### Proofs

- [`Libp2p.PbNext.ARM64.equal`](../../lean/Requirements/PbNextARM64Equal.lean) covers all nine claims for ARM64.
- [`Libp2p.PbNext.X86_64.equal`](../../lean/Requirements/PbNextX86_64Equal.lean) covers all nine claims for x86-64.
- [`Libp2p.PbNext.RISCV64.equal`](../../lean/Requirements/PbNextRISCV64Equal.lean) covers all nine claims for RISC-V.

## Function `libp2p_pb_bytes`

Writes one length-delimited protobuf field.

### Signature

```
libp2p_pb_bytes(request, source, destination, written) -> status
```

### Arguments

| Name | Role | Buffer |
|---|---|---|
| `request` | input | Four little-endian u64 words holding the field number, payload byte count, source offset and destination offset |
| `source` | input | Aligned base of the borrowed payload slice |
| `destination` | output | Aligned base of the encoded field slice |
| `written` | output | One little-endian u64 byte count |

### Returns

Returns status zero on completion. The caller advances its cursor by the count in `written`.

### Caller must

- Align each base to eight bytes. Both slice offsets are in the range 0 through 7.
- Supply a readable 32-byte request and the requested number of readable bytes starting at the source offset. The source slice may be empty.
- Provide space at the destination offset for the key varint, length varint and payload. The exact size is the sum of their lengths. All extents and the sum must fit without address wrap.
- Lend the two output slices exclusively. Keep them separate from one another, the input slices, code and return state. Keep the inputs stable through return. Concurrent calls may share immutable inputs.
- Select a field number permitted by the enclosing protocol. The encoder implements the full u64 key calculation.

### Function does

Writes the canonical unsigned varint for eight times the field number plus two modulo 2^64, then the canonical length varint, then an exact copy of the payload. Stores the total size at `written`. The addresses, field number, offsets and length are public. Payload bytes may be secret and are disclosed only as the prescribed payload in the output field. The encoded length depends only on public inputs.

### Function never

- Changes either input, writes outside the specified outputs or retains a pointer.
- Makes a call, accesses the OS or branches on a payload byte.

### Limits

Each varint takes at most ten bytes. The instruction bound is 200 plus eight times the payload length. The leaf allocates no stack space. On x86-64 it reads and consumes the eight-byte return address.

### ABI

- Role: L0.
- Local core function using the section 6 calling convention in signature order. It returns an unsigned eight-byte status.

### Reference

The [Lean reference](../../lean/Reference/PBBytes.lean) uses EthLib's protobuf encoder. The [model notes](../models/pb-bytes.md) describe the entry assumptions, linked images and checks.

### Proofs

Each statement covers the encoded bytes, count, status, register preservation, memory, termination, concurrency, public trace, disclosure, timing and effects.

| Proof | Expected statement | Systems |
|---|---|---|
| [Libp2p.PBBytes.ARM64.equal](../../lean/Proofs/PBBytesARM64Equal.lean) | [Equal requirements](../../lean/Requirements/PBBytesARM64Equal.lean) | Linux, Windows, macOS |
| [Libp2p.PBBytes.X86_64.equal](../../lean/Proofs/PBBytesX86_64Equal.lean) | [Equal requirements](../../lean/Requirements/PBBytesX86_64Equal.lean) | Linux, Windows, macOS |
| [Libp2p.PBBytes.RISCV64.equal](../../lean/Proofs/PBBytesRISCV64Equal.lean) | [Equal requirements](../../lean/Requirements/PBBytesRISCV64Equal.lean) | Linux |

## Function `libp2p_pb_varint`

Writes the canonical type-0 protobuf key and value as two fixed writer records.

### Signature

```
libp2p_pb_varint(input, output) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `input` | input | 16 bytes, aligned to 8 bytes. The little-endian u64 key at offset 0 and little-endian u64 value at offset 8 |
| `output` | output | 48 bytes, aligned to 8 bytes. Key record at offset 0 and value record at offset 24 |

Each output record holds a little-endian u64 byte count followed by 16 bytes containing the canonical varint and zero padding.

### Returns

- `0` after both records are written.

### Caller must

- Supply both complete buffers in disjoint accessible regions, disjoint from the callee's stack and code.
- Compute the type-0 key as `field << 3` in a u64. Copy only each record's counted bytes to the wire.

### Function does

- Writes the two canonical varints and preserves both input words.
- Uses the same linked instruction image as `libp2p_mplex_header`. Both names resolve to the paired writer entry.

### Effects

- Writes only the 48-byte result and its private stack. Makes no OS call.

### Limits

- Each varint uses at most 10 bytes.
- At most 32 private stack bytes, including a nested return address on x86-64. The incoming return address is read on x86-64.

### ABI

- Role: L0.
- Convention: The core ABI passes the input pointer first and the output pointer second and returns an unsigned 8-byte status.

### Reference

- [Pinned EthLib protobuf reference and adapter](../../lean/Reference/PBVarint.lean)
- [Assembly model and receipt checks](../models/pb-varint.md)

## Function `libp2p_pb_size`

Computes the encoded size of a length-delimited protobuf field.

### Signature

```
libp2p_pb_size(field, n, out) -> status
```

| Name | Role | Type |
|---|---|---|
| `field` | input | 8-byte aligned pointer to the little-endian u64 field number |
| `n` | input | 8-byte aligned pointer to the little-endian u64 payload length |
| `out` | output | 8-byte aligned pointer to an independent little-endian u64 result |

Returns zero and writes the key, length, and payload's combined byte count when it
fits in a u64. Returns `LIBP2P_PB_SIZE_OVERFLOW` (5) and leaves the output alone
if the sum exceeds the result range. The key argument is computed modulo
2^64 from the field number and wire type 2, matching the pinned encoder.

### Contract

- Caller must supply readable, aligned input words and an exclusive writable
  result slot outside the inputs, executable code, and the return slot.
- Function does read both words and store one complete result on success.
- Function never accesses the payload or writes the output on overflow.

- Role: L0. The symbol is local to its object.
- Own stack use is 8 bytes on x86-64 (return address) and zero on ARM64 and RISC-V.

### Reference

- [Pinned EthLib size reference](../../lean/Reference/PBSize.lean)
- [Instruction models and trust inventory](../models/pb-size.md)

## Function `libp2p_key_proto`

Writes the PublicKey protobuf for a validated key.

### Signature

```
libp2p_key_proto(slice, source, encoded) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slice` | input | Two little-endian u64 words giving the key byte count and start displacement |
| `source` | input | Aligned backing storage for the key |
| `encoded` | output | A u64 length followed by 40 byte slots |

### Returns

- Status 0 after writing the length and PublicKey protobuf.

### Caller must

- Supply a verified Ed25519 key of 32 bytes or a compressed secp256k1 key of 33 bytes. The count identifies the algorithm for these two encodings. The signing and Identify callers use the key and length derived by initialization.
- Use a displacement from 0 to 7. Provide at least displacement plus count readable bytes of source and 16 readable bytes of slice. Align each buffer to eight bytes and ensure that each extent fits without address wrap.
- Keep the inputs stable and own the 48-byte output exclusively, disjoint from both inputs, code and return storage.

### Function does

- Encodes the PublicKey Type and Data fields in that order. The Type is 1 for Ed25519 and 2 for secp256k1.
- Writes the protobuf starting at byte 8. Reports 36 or 37 bytes in the first word.

### Function never

- Changes inputs, writes beyond the reported bytes and length word, calls another routine or performs I/O.

### Effects

- Replaces the length word and used message bytes. The remaining slots retain their original bytes and the caller must exclude them from disclosure.
- Key bytes, type, count, displacement and addresses are public. The caller controls invocation timing and uses only the reported bytes.

### Limits

- At most 300 modeled instructions. The return address takes eight stack bytes on x86-64. ARM64 and RISC-V use no stack space.

### ABI

- Role: L0.
- Local symbol `libp2p_key_proto` uses the Section 6 core ABI. Argument order is `slice`, `source`, `encoded`.

### Reference

- The [Lean reference](../../lean/Reference/KeyProto.lean) uses the [pinned EthLib protobuf encoder](../../verification/pb-varint/lean/Imports/PROTOBUF-PIN.md) and [Varint](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Networking/Encoding/Varint.lean) for the [PublicKey message](https://github.com/bitminetech/asm-libp2p/blob/719d5c6ae1990876e570dfddd21401391e904eb9/docs/reference/peer-ids.md#function-libp2p_key_proto).

### Proofs

- `equal` covers the exact length and encoded bytes, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/key-proto.md).
- The [reference](../../verification/key-proto/ReferenceVectors.lean) and [direct vectors](../../verification/key-proto/vectors.c) cover 4,096 cases across both supported lengths, all eight displacements and 256 byte patterns.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.KeyProto.ARM64.equal`](../../lean/Proofs/KeyProtoARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/KeyProtoARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.KeyProto.X86_64.equal`](../../lean/Proofs/KeyProtoX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/KeyProtoX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.KeyProto.RISCV64.equal`](../../lean/Proofs/KeyProtoRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/KeyProtoRISCV64Equal.lean) | Linux |

## Function `libp2p_peer_id`

Writes the identity multihash of a validated public key.

### Signature

```
libp2p_peer_id(slice, source, encoded) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `slice` | input | Two little-endian u64 words giving the key byte count and start displacement |
| `source` | input | Aligned backing storage for the key |
| `encoded` | output | A u64 length followed by 48 byte slots |

### Returns

- Status 0 after writing the length and peer ID.

### Caller must

- Supply a verified Ed25519 key of 32 bytes or a compressed secp256k1 key of 33 bytes. The count identifies the algorithm for these two encodings. Initialization derives the public key with the selected algorithm and supplies its fixed length. The Noise caller verifies the type and size together before dispatch.
- Use a displacement from 0 to 7. Provide at least displacement plus count readable bytes of source and 16 readable bytes of slice. Align each buffer to eight bytes and ensure that each extent fits without address wrap.
- Keep the inputs stable and own the 56-byte output exclusively, disjoint from both inputs, code and return storage.

### Function does

- Encodes the PublicKey Type and Data fields in that order. The Type is 1 for Ed25519 and 2 for secp256k1.
- Writes the identity code 0, the single-byte protobuf length, and the protobuf. Reports 38 or 39 peer ID bytes in the first word.

### Function never

- Changes inputs, writes beyond the reported bytes and length word, calls another routine or performs I/O.

### Effects

- Replaces the destination peer ID length and used ID bytes. The remaining slots retain their original bytes and the caller must exclude them from disclosure.
- Key bytes, type, count, displacement and addresses are public. The caller controls invocation timing and uses only the reported bytes.

### Limits

- At most 300 modeled instructions. The return address takes eight stack bytes on x86-64. ARM64 and RISC-V use no stack space.

### ABI

- Role: L0.
- Local symbol `libp2p_peer_id` uses the Section 6 core ABI. Argument order is `slice`, `source`, `encoded`.

### Reference

- The [Lean reference](../../lean/Reference/PeerId.lean) uses the [pinned EthLib protobuf encoder](../../verification/pb-varint/lean/Imports/PROTOBUF-PIN.md) and [Varint](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Networking/Encoding/Varint.lean) for the [identity multihash](https://github.com/bitminetech/asm-libp2p/blob/0510704dd455c967aac33365220bab005601f2d3/docs/reference/peer-ids.md#function-libp2p_peer_id).

### Proofs

- `equal` covers the exact length and encoded bytes, ABI, memory safety, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/peer-id.md).
- The [reference](../../verification/peer-id/ReferenceVectors.lean) and [direct vectors](../../verification/peer-id/vectors.c) cover 4,096 cases across both supported lengths, all eight displacements and 256 byte patterns.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.PeerId.ARM64.equal`](../../lean/Proofs/PeerIdARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerIdARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerId.X86_64.equal`](../../lean/Proofs/PeerIdX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerIdX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.PeerId.RISCV64.equal`](../../lean/Proofs/PeerIdRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/PeerIdRISCV64Equal.lean) | Linux |

## Function `libp2p_der_int`

Writes an unsigned 256-bit number as a minimal DER INTEGER.

### Signature

```
libp2p_der_int(src, dst, written) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `src` | input | 32 big-endian bytes |
| `dst` | output | 35 bytes of capacity |
| `written` | output | One little-endian u64 |

### Returns

- Returns status 0 and records the encoded size, from 3 through 35 bytes.

### Caller must

- Supply the indicated accessible, non-wrapping regions. Align `written` to eight bytes. Keep the input stable and the outputs exclusive and separate from each other, input, stack, code and return storage.
- Permit disclosure of the encoding, leading-zero count and sign padding. Addresses and layout are public. The caller controls invocation time and must expose only the written prefix.

### Function does

- Removes leading zero bytes while keeping one byte for zero. Prepends a zero if the first remaining byte has its high bit set. Writes tag 0x02, the content length and the resulting bytes, then reports the total length.

### Function never

- Changes the source or unused capacity, retains pointers, invokes a callee or performs an OS action.

### Limits

- Executes at most 273 instructions on x86-64 and 272 on ARM64 and RISC-V. Uses eight bytes for the x86-64 return address and no stack on the other ISAs.

### ABI

- Role: L0.
- Local symbol `libp2p_der_int` takes source, destination and written-length pointers in that order under the Section 6 core ABI.

### Reference

- The [Lean reference](../../lean/Reference/DerInt.lean) reads the unsigned scalar with [EthLib ByteOrder](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/ByteOrder.lean) and applies [EthLib ecdsaInteger](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean).

### Proofs

- `equal` establishes exact output and length, independence from prior contents, ABI, memory and resource bounds, termination, concurrency, timing, disclosure and effects under the [model assumptions](../models/der-int.md).
- The [direct](../../verification/der-int/vectors.c) and [reference](../../verification/der-int/ReferenceVectors.lean) vectors cover 8,192 combinations of zero prefix, first byte and deterministic suffix, including zero and both sign-padding cases.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.DerInt.ARM64.equal`](../../lean/Proofs/DerIntARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerIntARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.DerInt.X86_64.equal`](../../lean/Proofs/DerIntX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerIntX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.DerInt.RISCV64.equal`](../../lean/Proofs/DerIntRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerIntRISCV64Equal.lean) | Linux |

## Function `libp2p_der_encode`

Writes an ECDSA signature as a DER SEQUENCE of two INTEGERs.

### Signature

```
libp2p_der_encode(src, dst, written) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `src` | input | Two 32-byte big-endian unsigned numbers, r then s |
| `dst` | output | 72 bytes of capacity |
| `written` | output | One little-endian u64 |

### Returns

- Returns status 0 and records the total length, from 8 through 72 bytes.

### Caller must

- Supply the indicated non-wrapping regions, keep the input stable and align `written` to eight bytes. Keep outputs exclusive and separate from each other, input, stack, code and return storage.
- Permit disclosure of the encoded signature, leading-zero counts and sign padding. Addresses and layout are public. The caller controls invocation time and exposes only the written prefix.

### Function does

- Encodes r and s with `libp2p_der_int` and prefixes the pair with tag 0x30 and the length of the two INTEGERs.

### Function never

- Writes beyond the encoded length, retains pointers or makes an OS call.

### Limits

- Executes at most 576 instructions including both calls. The stack including nested calls requires 64 bytes on ARM64, 56 on x86-64 including return slots and 48 on RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_der_encode` takes source, destination and written-length pointers in that order under the Section 6 core ABI.

### Reference

- The [Lean reference](../../lean/Reference/DerEncode.lean) reads the two unsigned scalars with [EthLib ByteOrder](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/ByteOrder.lean) and calls [EthLib encodeEcdsaSignature](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean).

### Proofs

- `equal` covers the complete signature and length, both integer calls and their preconditions, preservation, ABI, memory, resource bounds, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/der-encode.md).
- The [direct](../../verification/der-encode/vectors.c) and [reference](../../verification/der-encode/ReferenceVectors.lean) vectors exercise 8,192 combinations of r and s widths and sign bits. Cases include both scalars zero, maximal length and embedded zero bytes.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.DerEncode.ARM64.equal`](../../lean/Proofs/DerEncodeARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerEncodeARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.DerEncode.X86_64.equal`](../../lean/Proofs/DerEncodeX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerEncodeX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.DerEncode.RISCV64.equal`](../../lean/Proofs/DerEncodeRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerEncodeRISCV64Equal.lean) | Linux |

## Function `libp2p_der_get`

Reads a canonical positive DER INTEGER at a public input offset.

### Signature

```
libp2p_der_get(input, bounds, next, magnitude) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `input` | input | Unvalidated wire bytes |
| `bounds` | input | Four little-endian u64 words giving count, start, next capacity and magnitude capacity |
| `next` | output | One little-endian u64 |
| `magnitude` | output | 32 big-endian bytes |

### Returns

- Status 1 indicates fewer than 8 bytes for `next` or fewer than 32 for `magnitude`. Neither output changes.
- Status 0 reports a parsing outcome. A zero next offset means rejection and leaves the magnitude unchanged. A positive offset locates the first byte after the INTEGER.

### Caller must

- Align the four buffers to eight bytes and establish accessible, non-wrapping extents independently of the wire data. Supply 32 bytes for bounds. Keep count and capacities within the respective extents. The start may be any unsigned word.
- Keep the input and bounds stable. Own each output exclusively and separate it from the other output, inputs, stack, executable code and return storage.
- Treat addresses, bounds and wire bytes as public. Control invocation timing and expose only the indicated results.

### Function does

- Accepts tag 0x02 and a short length from 1 through 33 when the full value fits. Rejects negative or zero values, redundant leading zeros and magnitudes wider than 32 bytes. A leading zero is permitted only when required to keep the next octet positive.
- Right-aligns the unsigned magnitude in 32 bytes with zero padding. Trailing input remains available to the caller.

### Function never

- Reads beyond the declared count, changes input, writes spare capacity, retains a pointer or calls another routine or the OS.

### Limits

- Executes at most 256 instructions. Uses eight bytes on x86-64 for the return slot and no stack on ARM64 or RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_der_get` takes input, bounds, next and magnitude pointers in that order under the Section 6 core ABI.

### Reference

- The [reference parser](../../lean/Reference/DerGet.lean) implements the single-INTEGER prefix of the pinned [EthLib DER format](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean). The [canonical prefix proof](../../lean/Proofs/DerGetReference.lean) establishes that each accepted prefix equals the EthLib re-encoding and represents a positive value below 2^256.

### Proofs

- `equal` covers the parsed offset and magnitude, canonical encoding, rejection, capacity failure, rollback, preservation, ABI, memory, resource bounds, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/der-get.md).
- The [direct](../../verification/der-get/vectors.c) and [reference](../../verification/der-get/ReferenceVectors.lean) vectors cover 4,608 combinations of lengths, sign bits, starts, truncation, trailing data, invalid tags and undersized outputs.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.DerGet.ARM64.equal`](../../lean/Proofs/DerGetARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerGetARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.DerGet.X86_64.equal`](../../lean/Proofs/DerGetX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerGetX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.DerGet.RISCV64.equal`](../../lean/Proofs/DerGetRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerGetRISCV64Equal.lean) | Linux |

## Function `libp2p_der_decode`

Reads a complete DER SEQUENCE of positive ECDSA scalars r and s.

### Signature

```
libp2p_der_decode(input, bounds, found, signature) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `input` | input | Unvalidated wire bytes |
| `bounds` | input | Three little-endian u64 words giving count, found capacity and signature capacity |
| `found` | output | One little-endian u64 |
| `signature` | output | Two 32-byte big-endian scalars |

### Returns

- Status 1 indicates fewer than 8 bytes for `found` or fewer than 64 for `signature`. Neither output changes. Status 0 reports an outcome in `found`, with 1 for acceptance and 0 for rejection.

### Caller must

- Align all buffers to eight bytes. Supply 24 stable bytes of bounds and non-wrapping accessible extents covering all declared lengths. Keep input stable, outputs separate and exclusive, and writable storage separate from code, stack and borrowed inputs.
- Treat the input and layout as public. Control invocation timing and use the decoded signature only after acceptance.

### Function does

- Checks tag 0x30 and a single length octet covering the entire remaining input. Requires 8 through 72 bytes in total. Reads exactly two canonical positive INTEGERs using `libp2p_der_get`.
- A rejected input may leave successfully decoded components in the output. The caller discards those components.

### Function never

- Reads beyond the declared count, writes spare output capacity, retains pointers or performs an OS action.

### Limits

- Executes at most 576 instructions including both calls. Uses 88 bytes of stack on x86-64 including return slots and 80 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Local symbol `libp2p_der_decode` takes input, bounds, found and signature pointers in that order under the Section 6 core ABI.

### Reference

- The [Lean reference](../../lean/Reference/DerDecode.lean) tracks each integer already written. The proof establishes both directions of agreement with [EthLib decodeEcdsaScalars](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean), including rejection of zero scalars and redundant padding.

### Proofs

- `equal` covers the status, acceptance flag and partial or complete signature, both integer calls and their preconditions, preservation, ABI, memory, resource bounds, termination, concurrency, public trace, disclosure, timing and effects under the [model assumptions](../models/der-decode.md).
- The [direct](../../verification/der-decode/vectors.c) and [reference](../../verification/der-decode/ReferenceVectors.lean) vectors exercise 65,536 cases across scalar widths, sign padding, corrupt tags, truncated inputs, trailing bytes and short outputs.

| Registered theorem | Expected statement | Targets |
|---|---|---|
| [`Libp2p.DerDecode.ARM64.equal`](../../lean/Proofs/DerDecodeARM64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerDecodeARM64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.DerDecode.X86_64.equal`](../../lean/Proofs/DerDecodeX86_64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerDecodeX86_64Equal.lean) | Linux, Windows, macOS |
| [`Libp2p.DerDecode.RISCV64.equal`](../../lean/Proofs/DerDecodeRISCV64Equal.lean) | [`Equal requirements`](../../lean/Requirements/DerDecodeRISCV64Equal.lean) | Linux |

## Test vectors

- [`varint_put.c`](../../tests/runner/varint_put.c) checks nine explicit byte
  vectors, including 7-bit boundaries, the 63-bit format boundary and the
  maximum u64. The pinned-container runner executes them on all three Linux
  ISAs and also checks input preservation, output padding and adjacent guards.
- Scenarios of [tests/runner/runner.c](../../tests/runner/runner.c): peer_id, and every connection between nodes with Ed25519 and secp256k1 keys.
- transport-interop of libp2p/test-plans ([tests/interop/](../../tests/interop/)): every implementation checks the peer ID and identity signature of the node.

## Results

<!-- CI generates the tick table for each function here. -->

### `libp2p_varint_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_varint_len`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_varint_get`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_pb_next`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_pb_bytes`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_pb_varint`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ |  | ✅ | ✅ |
| ARM64 | ✅ |  |  | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_pb_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_key_proto`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_peer_id`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_der_int`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_der_encode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_der_get`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_der_decode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
