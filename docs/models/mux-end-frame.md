# Multiplexer frame completion

## Scope

The [pinned multiplexer requirements](https://github.com/bitminetech/asm-libp2p/blob/ab54ce8b56ef9de0a117ad86776af54f98b8e850/docs/reference/muxers.md#function-libp2p_mux_end_frame) define the effects of RST and FIN. The [reference lemmas](../../lean/Proofs/MuxEndFrameReference.lean) establish reset priority and absence of stream work for inactive rows. The model uses the checked [termination](stream-kill.md) and [remote FIN](stream-remote-fin.md) implementations.

## Assumptions

- The caller supplies a [consistent snapshot](../../lean/Requirements/MuxEndFrame.lean) of the current row before clearing the connection field. The invoked child receives its documented entry conditions after the clear. A missing index has no row to dereference.
- Buffers and the call stack are disjoint, readable and writable as specified. The caller has exclusive access through return and retains ownership of action publication.
- The environment supplies executable text, a valid return and mapped memory. RISC-V uses the ordinary user RAM and translation profile. The selected row, control flags, buffer addresses, stack, capacity decisions and release path are public.
- The trusted base includes the Lean kernel, pinned ISA semantics and decoders, loader, binary comparison tools and vector harness.

## Checks

- The [linked checker](../../verification/mux-end-frame/check-linked.py) checks the three caller frames and descriptor setup, resolved instructions and all child images down to heap release for both the runner and direct vector executable.
- The [Lean](../../verification/mux-end-frame/ReferenceVectors.lean) and [assembly](../../verification/mux-end-frame/vectors.c) suites each exercise 15,360 cases. They include missing and inactive rows, both flags together, duplicate FIN, action capacity limits, queue lengths, owned allocations and peer links.
