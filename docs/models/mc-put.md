# Message cache insertion

The model describes inserting a message at the cache head, including eviction from a full ring.

## Source

- The [pinned cache rule](https://github.com/bitminetech/asm-libp2p/blob/c730d93ac01bac286a6a5f2117c2a66da3acc156/docs/reference/gossipsub.md#function-libp2p_mc_put) defines the operation.
- The [reference](../../lean/Reference/McPut.lean) composes the existing heap and index models with fixed row stores and a counter loop.
- The [three equal claims](../reference/gossipsub.md#function-libp2p_mc_put) bind the models to the core ABI.

## Assumptions

- The trusted caller establishes the [layout and request conditions](../../lean/Requirements/McPut.lean), payload ownership and the callee entry conditions. The two production adapters stage the ID before insertion.
- The environment provides mapped code, an aligned private stack, a legal return and stable access to the declared buffers. RISC-V uses ordinary mapped user RAM.
- The loader preserves every checked instruction and call target.
- The Lean kernel, pinned ISA semantics and decoders, linker, binary extraction tools and test harness are trusted.
- The public trace fixes addresses, ring geometry and position, insertion probes and the deletion and heap request on full rings.

## Checks

- The [ring and heap lemmas](../../lean/Proofs/McPutReference.lean) bound every edit and show that the victim is the head when full.
- The [linked-image check](../../verification/mc-put/check-linked.py) pins the two production callers and the images of insertion, eviction, heap release, index deletion and index insertion in the production and test executables.
- The [assembly cases](../../verification/mc-put/vectors.c) and [Lean cases](../../verification/mc-put/ReferenceVectors.lean) cover every head and occupancy for capacities one through eight and ID lengths one through 32. They include cyclic collisions, coalescing and the largest counter array.
