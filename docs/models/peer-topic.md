# Peer subscription notifications

## Reference

The pinned [subscription operation](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/gossipsub.md#function-libp2p_peer_topic) and [record layout](https://github.com/bitminetech/asm-libp2p/blob/2889967fd3132a0fbeec5a90cee0eff7d41771ca/docs/reference/gossipsub.md#type-peertopicaction) define the local notification. The Lean reference combines [Handle.pack](../../lean/Reference/Handle.lean) and [ActionReserve](../../lean/Reference/ActionReserve.lean) with the little-endian record fields. The subscription policy belongs to the caller.

## Execution

The leaf checks the room before any store. It clears the final word of the record, writes the name length and copies the public bytes. For an empty name the length occupies the cleared word. For aligned nonempty names the copy overwrites the entire cleared word. Otherwise the remaining bytes are zero. The proof follows each instruction, including the branch back to the loop, and covers insufficient room and zero through 256 bytes.

The [linked-image checker](../../verification/peer-topic/check-linked.py) checks the entry image, direct test branch, stack setup, both request adapters, call destinations and continuations. The machine proofs begin at the leaf entry. The caller supplies valid handles, the subscription decision and the buffers described in the [contract](../reference/gossipsub.md#function-libp2p_peer_topic). The proofs assume the core ABI, loaded code, an executable return address, private action storage and unchanged input buffers. RISC-V uses ordinary mapped RAM, the stated translation and instruction profile and physical separation of writes from code and borrowed data.

All arguments are public. For fixed public inputs the address and control traces are independent of other memory contents. The timing model assumes fixed instruction costs for this trace. It excludes physical cache, speculation and scheduling effects. The trust boundary includes the kernel, pinned ISA models, scoped x86 decoder, binary readers, toolchain and vector harness.
