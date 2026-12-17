# GossipSub candidate selection

The [Lean reference](../../lean/Reference/Candidates.lean) filters peer slots for one topic in slot order.

## Source

- The [pinned requirements](https://github.com/bitminetech/asm-libp2p/blob/c04dec392df74efad055d222e7f4d5edf077948d/docs/reference/gossipsub.md#function-libp2p_candidates) specify the filter and the returned count.
- The [original implementation](https://github.com/bitminetech/asm-libp2p/blob/c04dec392df74efad055d222e7f4d5edf077948d/asm/core/arm64/gossip_in.s) supplies the mask layout, deadline comparison and strict rejection test.
- The filter uses [stream readiness](../../lean/Reference/GsReady.lean) and the [binary64 ordering](../../lean/Reference/SortScore.lean). The [layout](../../lean/Requirements/Candidates.lean) specifies field addresses and storage bounds.

## Assumptions

- The [buffer contract](../reference/gossipsub.md#function-libp2p_candidates) specifies exclusive access and bounds. Callers select the topic column, prepare the six transfer words and supply the scratch list.
- The pinned ISA models, loader, kernel and binary tools are trusted.

## Checks

- The [reference proof](../../lean/Proofs/CandidatesReference.lean) relates the comparison keys to the score predicate. Signed zeros compare equally. An unordered comparison leaves the peer eligible.
- Each ISA proof covers the scan, result count, slot order and preservation of memory outside the writable buffers. The instruction bound depends on peer count.
- The [linked checker](../../verification/candidates/check-linked.py) checks the leaf image, all seventeen calls from nine functions, the argument setup, the result load and the direct vector entry.
