# Identify

The identify protocol.

## Contents

### Functions

- [`libp2p_observed`](#function-libp2p_observed): writes the binary multiaddr of an address.
- [`libp2p_identify`](#function-libp2p_identify): answers an identify stream.

## Spec

- Document: [identify/README.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/identify/README.md), libp2p/specs at commit c750236.
- Section: The Identify message and the identify protocol (`/ipfs/id/1.0.0`), as a responder. go-libp2p and js-libp2p ask for it before they open gossipsub streams.

## Function `libp2p_observed`

Writes the binary multiaddr of a TCP or QUIC address. See the [model and reference provenance](../models/observed.md).

### Signature

```
libp2p_observed(addr*, quic*, encoded*) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `addr` | input | 32-byte [`Address`](node.md#type-address) |
| `quic` | input | 8-byte little-endian selector, zero for TCP and nonzero for QUIC |
| `encoded` | output | 8-byte little-endian length followed by a 24-byte byte array |

### Caller must

- Provide three disjoint buffers with the declared sizes and 8-byte alignment.
- Keep the address record and selector readable and the output writable for the duration of the call. Concurrent calls may share read-only inputs and use distinct output buffers.
- Treat the family, port, address and transport selector as public, including the timing and use of the call.

### Function does

- Encodes `/ip4` (code 4, four address bytes) or `/ip6` (code 41, sixteen address bytes).
- Appends `/tcp` (code 6) or `/udp` (code 273), followed by the port in big-endian order.
- Appends `/quic-v1` (code 461, encoded as `cd 03`) for QUIC. This is the RFC 9000 protocol used by asm-quic.
- Stores the wire length and zero-fills the rest of the output byte array. Returns status 0.

### Function never

- Writes outside the fixed output buffer.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_observed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). Returns status 0.
- Argument order: `addr`, `quic`, `encoded`.

### Reference

The Lean adapter uses `Multiformats.Multiaddr.toBytes` from
`etheorem/leanp2p@f7ea7f1969a086f0ff0e77dc05e269d08cc42043` for the wire bytes
in the fixed output. See the [reference adapter](../../lean/Reference/Observed.lean).

### Proof

The Section 8 proof ID is `equal`. The target profiles are Linux, Windows and
macOS on [ARM64](../../lean/Requirements/ObservedARM64Equal.lean) and
[x86-64](../../lean/Requirements/ObservedX86_64Equal.lean), and ordinary user
RAM on Linux [RISC-V](../../lean/Requirements/ObservedRISCV64Equal.lean).
The common core entry uses the platform loader and calling convention.
The [model inventory](../models/observed.md) records the trusted boundary.

## Function `libp2p_identify`

Writes the Identify message on a stream the peer opened, then closes it.

### Signature

```
libp2p_identify(stream)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | state | [`Stream`](streams.md#type-stream) slot |

### Function does

- Queues one Identify protobuf with its varint length: publicKey (1), observedAddr (4, the address of the connection, with `/udp` and `/quic-v1` on QUIC), protocols (3: "/ipfs/id/1.0.0", "/meshsub/1.3.0" when `gossipsub_v13` is on, "/meshsub/1.2.0" when `gossipsub_v12` is on, "/meshsub/1.1.0" and the protocols of the config), then protocolVersion (5) and agentVersion (6) when the config sets them.
- Then marks the stream to close after the message.
- Closes the stream without a message when the heap has no block for it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 240 bytes on x86-64 (return address included), 240 bytes on ARM64, 256 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_identify`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6), with the state in x27, r15 or s9 and, inside `libp2p_step`, the scratch in x28, r14 or s10 (ARM64, x86-64, RISC-V).
- Argument order: `stream`.

## Test vectors

- transport-interop of libp2p/test-plans ([tests/interop/](../../tests/interop/)): go, js and rust libp2p identify the node.
- gossipsub runs with go-libp2p and js-libp2p peers in the live mainnet test ([tests/mainnet/](../../tests/mainnet/)).

## Results

<!-- CI generates the tick table for each function here. -->

### `libp2p_observed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_identify`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
