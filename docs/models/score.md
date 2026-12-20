# GossipSub peer score

## Source and arithmetic

The [GossipSub v1.1 specification](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function) and [leanp2p score model](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/libp2p/protocols/Libp2p/Protocols/Gossipsub/Score.lean) describe the score terms. The [node requirements](https://github.com/bitminetech/asm-libp2p/blob/0e95b8ce3c4613aa7d6102f202b51fbd79f32eb3/docs/reference/scoring.md#function-libp2p_score) supply the counter layout and rounding rule. The [reference](../../lean/Reference/PeerScore.lean) sums P1, P3, P2, P3b and P4 in that order, rounds each operation separately and applies the topic cap before P5, P6 and P7. The score is a binary64 bit pattern. The profile determines NaN handling. Clock subtraction and division use unsigned words.

## Entry and observables

The [layout](../../lean/Requirements/PeerScore.lean) requires complete tables and an in-range peer index. The peer pointer borrows a slot in State. The clock supplies one readable word. The result occupies a separate aligned word. The caller supplies a private stack, executable code and a valid return address. Scoring configuration, topic and peer records, time, addresses, table sizes and code locations are public. Enabled scoring calls `peer_idx`, then `params` for each topic, `pt` for each active topic, and `ip_count` for the peer address. Disabled scoring skips these calls.

Use round-to-nearest with ties to even, gradual underflow and masked floating-point exceptions. On x86-64, clear DAZ and FTZ. The low six MXCSR exception flags may accumulate. On ARM64, use the default binary64 arithmetic profile. The caller keeps all input bytes stable and grants exclusive write access to the result and private stack through the nested calls. Platform adapters must enter with the internal calling convention and preserve those conditions.

Public traces describe architectural execution. They do not bound physical floating-point or division latency, cache contention or scheduling. Platform loading, memory mapping and enforcement of exclusive access remain external obligations.

## RISC-V binary64 model

The [pinned Sail import](https://github.com/opencompl/sail-riscv-lean/tree/51c635c460125ac87955d061fcd902ce03b8011f/LeanRV64D) gives the floating-point register cells an eight-bit width and leaves binary64 arithmetic primitives external. The [local RV64D model](../../lean/Models/PeerScoreRISCV64Binary64.lean) carries a 64-bit value per floating-point register across instructions. It mirrors the low byte through the imported register write and uses Sail for dirty context, sticky flags, memory accesses and minimum comparison. The arithmetic uses the executable nearest-even conversion, addition, subtraction and multiplication models from the counter and decay references. This assumes RV64D, separate integer and floating-point files, and round-to-nearest with ties to even. The model leaves the imported source unchanged.

The [dispatcher](../../lean/Models/PeerScoreRISCV64Execution.lean) consumes decoded operands. [Linked image checks](../../verification/score/check-linked.py) cover the function, its callers and its four direct callees. The [Lean cases](../../verification/score/ReferenceVectors.lean) and [assembly cases](../../tests/runner/score.c) exercise scoring, threshold boundaries and exceptional binary64 inputs. The checks rely on the pinned models, compiler and linker, binary extraction, preservation of code and destinations by the loader, and the vector harness.
