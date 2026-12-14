# Peer lookup

The lookup returns the state-relative offset of the first occupied record whose declared peer ID equals the query.

## Source

- The [slot layout and reference](https://github.com/bitminetech/asm-libp2p/blob/58bec53a8ca748a1203752f6ad0c32fde286841b/lean/Reference/PeerFind.lean) use [EthLib byte prefixes](https://github.com/bitminetech/ethlib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Bytes.lean). Each comparison reads only the declared prefix. Free records and unused ID capacity may contain arbitrary bytes.
- The linked [ARM64](https://github.com/bitminetech/asm-libp2p/blob/58bec53a8ca748a1203752f6ad0c32fde286841b/lean/Models/PeerFindARM64.lean), [x86-64](https://github.com/bitminetech/asm-libp2p/blob/58bec53a8ca748a1203752f6ad0c32fde286841b/lean/Models/PeerFindX86_64.lean) and [RISC-V](https://github.com/bitminetech/asm-libp2p/blob/58bec53a8ca748a1203752f6ad0c32fde286841b/lean/Models/PeerFindRISCV64.lean) programs implement the [peer lookup contract](../reference/connections.md#function-libp2p_peer_find) and invoke [byte-string comparison](byte-comparison.md).

## Assumptions

- The external caller supplies the independently accessible state and buffer extents, stack space, alignment, ownership and public input classifications specified in the contract. The internal caller uses the connection's ID and length fields and a private output word. The linked-image check covers both call sites. The lookup proof assumes the rest of the caller's obligations.
- The trusted loader maps the checked code and fixed relative calls at the modeled addresses with executable permissions. It supplies a valid return address, the target core ABI, ordinary memory, and the CPU features of the pinned ISA models. No dispatch or native adapter intervenes.
- The verifier compares both the final runner and the direct vector executable against the exported Lean images of the lookup and both comparison routines. The binary parser, LLVM symbol and disassembly tools, link maps and extraction scripts are trusted for this comparison. The Lean kernel, pinned ISA semantics and reviewed reference definitions form the proof boundary.
- Public address and control traces may reveal the first matching position. The permitted peer schedules are finite and spare protected memory. The architectural timing assumption excludes physical side channels outside the instruction model.
