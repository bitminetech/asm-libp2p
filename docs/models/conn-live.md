# Connection phase predicate

The model covers `libp2p_conn_live` from entry to the caller’s return address. The function reads an unsigned little-endian phase word, writes one Boolean word and returns zero status. [Function contract](../reference/connections.md#function-libp2p_conn_live)

The requirements at `9fb326b3075055e5044584d7dbda5db12bde5c41` define the original SECURITY through OPEN interval in `docs/reference/connections.md` and fix its numeric codes and field width in `include/state.inc`. The reference directly tests the inclusive unsigned interval from 3 to 6. Its vectors cover every named phase and unsigned values above the native field width. [Reference](../../lean/Reference/ConnLive.lean)

| ISA | Retired instructions | Model, requirements and theorem |
|---|---:|---|
| ARM64 | 8 | [Model](../../lean/Models/ConnLiveARM64.lean), [requirements](../../lean/Requirements/ConnLiveARM64Equal.lean), [equal](../../lean/Proofs/ConnLiveARM64Equal.lean) |
| x86-64 | 9 | [Model](../../lean/Models/ConnLiveX86_64.lean), [requirements](../../lean/Requirements/ConnLiveX86_64Equal.lean), [equal](../../lean/Proofs/ConnLiveX86_64Equal.lean) |
| RV64 | 6 | [Model](../../lean/Models/ConnLiveRISCV64.lean), [requirements](../../lean/Requirements/ConnLiveRISCV64Equal.lean), [equal](../../lean/Proofs/ConnLiveRISCV64Equal.lean) |

- The caller and loader establish disjoint aligned input and output words, the executable image and return target, and the ordinary ABI return frame. The x86-64 proof uses canonical mapped user memory. RV64 uses ordinary user RAM and the compressed scalar profile. [Shared ISA model pins](peer-at.md)
- Any finite schedule of peer writes at instruction boundaries is allowed when it respects the protections for the mapped code fetch granules, input, output and return frame. Execution preserves those peer writes.
- The architectural timing model assumes data-independent latency for the scalar operations. The executed instructions and memory addresses depend only on public placement, with the Boolean word as the only disclosed value.
- The linked checker validates the leaf bytes and all three original incoming call edges, including their stack allocations, phase copies, argument setup and result consumption. [Linked checker](../../tests/verify/conn_live_linked_image.py) · [Native vectors](../../tests/runner/conn-live.c)
