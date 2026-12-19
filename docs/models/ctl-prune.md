# Receiving a GossipSub PRUNE

## Reference and scope

The [pinned repository requirements](https://github.com/bitminetech/asm-libp2p/blob/31f4df26d5d94200dc6ad7c7a1c7e13000813bba/docs/reference/gossipsub.md#function-libp2p_ctl_prune) specify removal, backoff and ignored peer exchange records. The [reference](../../lean/Reference/CtlPrune.lean) composes the [EthLib-backed field reader](pb-next.md) and [mesh removal](mesh-remove.md). The local message rules specify the last accepted fields, stopping on malformed input, the configured default and unsigned deadline arithmetic. The count, alignment and storage invariants are in the [buffer contract](../../lean/Requirements/CtlPrune.lean).

The RPC control caller constructs a 48-byte request and passes the aligned message base, topic table and peer’s membership row. Topic selection checks the used word, length and bytes directly. On a valid topic table the old hash prefilter could only skip nonmatches. The search no longer relies on the cached hash. A miss preserves the tables. A hit can extend the cell’s backoff. A joined cell also permits updates to membership, the failure score and the topic’s mesh count.

## Execution and public information

The caller supplies exclusive writable storage, a private stack, stable input, valid code and return sites and the callee environments specified for [ARM64](../../lean/Models/CtlPruneARM64Entry.lean), [x86-64](../../lean/Models/CtlPruneX86_64Entry.lean) and [RISC-V](../../lean/Models/CtlPruneRISCV64Entry.lean). The proofs follow each field reader call, byte comparison and conditional removal on the running machine. They establish the nested arguments and any saved slots needed after each call. On RISC-V the field reader also preserves register initialization. The scoring operation may update floating-point status as described in the mesh removal model.

Message and request data, placement, topic names, membership and scoring fields are public. Equal public calls have matching fetch and data access traces, including nested calls. Timing assumes fixed latency for the listed operations, including multiplication, and inherits the callee timing assumptions. Speculation and physical leakage are outside the model.

The [image checker](../../verification/ctl-prune/check-linked.py) checks the caller, both direct callees and nested scoring code. The [reference vectors](../../verification/ctl-prune/ReferenceVectors.lean) and [executable vectors](../../verification/ctl-prune/vectors.c) cover 1,208 cases per ISA.
