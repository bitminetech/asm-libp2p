# Peer and topic score decay

## Source

The [pinned scoring requirements](https://github.com/bitminetech/asm-libp2p/blob/4a62b127431d623cce25234c14057ea9f8228970/docs/reference/scoring.md#function-libp2p_score_decay) specify which counters decay. The [reference](../../lean/Reference/ScoreDecay.lean) iterates over peer and topic indices. It uses the [topic activation predicate](../../lean/Reference/Params.lean) and applies the existing [binary64 decay operation](../../lean/Reference/Decay.lean) in counter order. Each ISA uses the corresponding primitive's result, including its NaN handling.

## Assumptions

The [request and layout](../../lean/Requirements/ScoreDecay.lean) describe an initialized state. Each peer occupies 184 bytes, each topic 456 bytes and each peer-topic record 64 bytes. The table offsets, counts and scoring fields agree with the input snapshot. Each selected counter is aligned, fits in state and is separate from its factor, the threshold and control fields. The caller grants exclusive access through return. The loader supplies ordinary mapped memory, executable code for both functions and a valid return address. Each reachable child call must meet the entry conditions of the linked decay primitive.

[ARM64](../../lean/Models/ScoreDecayARM64Contract.lean) saves its frame pointer and link in 16 bytes. [x86-64](../../lean/Models/ScoreDecayX86_64Contract.lean) needs 32 bytes below the incoming stack pointer including the nested return word. [RISC-V](../../lean/Models/ScoreDecayRISCV64Contract.lean) reserves 64 bytes, requires initialized integer registers and protects code and stack from physical aliases. The child may accrue floating-point flags.

## Observations

State and stack addresses, table layout, scoring controls, counters, factors and threshold are public. The proof matches each dispatcher segment to the schedule, including unused rows and empty loops. Each of the five call sites uses the verified decay routine. Its data-dependent trace contributes to the total trace. The bound counts at most two fixed segments plus four per peer and six per peer-topic pair. Each segment has at most 16 dispatcher instructions and one bounded child call. The timing claim concerns the modeled instruction classes and public control and memory traces. It excludes physical side channels.
