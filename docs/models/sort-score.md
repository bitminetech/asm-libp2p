# Peer score ordering

The [Lean reference](../../lean/Reference/SortScore.lean) describes stable insertion by descending heartbeat score.

## Source

- The [pinned requirements](https://github.com/bitminetech/asm-libp2p/blob/543e7fa91b14cf16c6b017deb066bedbef834214/docs/reference/gossipsub.md#function-libp2p_sort_score) specify the ordering and tie rule.
- The [original comparison](https://github.com/bitminetech/asm-libp2p/blob/543e7fa91b14cf16c6b017deb066bedbef834214/asm/core/arm64/heartbeat.s) stops when the previous score is greater than or equal to the new score. An unordered comparison continues shifting.
- The [peer stride](../../lean/Reference/PeerAt.lean) and [score address](../../lean/Requirements/SortScore.lean) select the field read by the sorter.

## Assumptions

- The [interface](../reference/gossipsub.md#function-libp2p_sort_score) specifies storage bounds and access rights. Mesh maintenance supplies the table base and stages the count in its frame.
- The pinned ISA models, loader, kernel and binary tools are trusted.

## Checks

- The [reference proof](../../lean/Proofs/SortScoreReference.lean) relates integer comparison keys to the signed magnitude order. Both zeros have the same rank. A NaN in the new position gets a key above every numeric value. A preceding NaN gets a key below every numeric value.
- The [execution plan](../../lean/Proofs/SortScorePlan.lean) bounds the insertion loops. The expected result requires a permutation with stable numeric ties for every list and descending order for lists without NaNs.
- The [linked checker](../../verification/sort-score/check-linked.py) checks the complete image, both mesh maintenance call sites and the vector entry. The sorter reads the selected scores directly. The separate median lookup remains covered by the [list score checker](../../tests/verify/list_score_linked_image.py).
