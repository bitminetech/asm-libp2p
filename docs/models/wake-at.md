# Wake deadline model

[`libp2p_wake_at`](../reference/node.md#function-libp2p_wake_at) takes two disjoint eight-byte words and returns status zero. The [repository reference](../../lean/Reference/WakeAt.lean) defines the unsigned minimum over the entire 64-bit domain. The leaf reads the proposed time then the previous deadline. It writes exactly eight little-endian bytes only when the proposed time is earlier. Equality retains the original state. The leaf makes no subordinate calls, allocations or OS operations.

## Entry and callers

| Input source | Initialization and ownership |
|---|---|
| Current deadline | `libp2p_step` checks `SC_TOTAL` against the scratch size, then initializes `SC_WAKE` at bytes 24–31 before calling the timers, drain and QUIC paths. Times are naturally aligned under the caller's aligned scratch borrow. |
| Step's time | `libp2p_step` also initializes `SC_NOW` at bytes 16–23. The node, mux and QUIC paths borrow that word. The reference proof checks this separation directly. |
| Heartbeat and decay | `libp2p_gossip_timers` passes live initialized state fields at 0x618 and 0x628, within the state header and disjoint from scratch. The call borrows each field without transferring ownership. |
| Computed time | `libp2p_timers`, `libp2p_gossip_timers` and `libp2p_quic_pump` store their computed time in a reserved local word before passing its address. The slot starts at caller SP +32 on x86-64, +96 on ARM64 and +112 on RISC-V. These lie in the 56-byte x86-64 stack allocation, 112-byte ARM64 frame and 128-byte RISC-V frame, after the prior live local or saved-register area. On x86-64, the leaf return address is pushed below the caller's SP. |

The external caller establishes the mapped extents, alignment and pairwise separation of live state, scratch and stack storage. The scratch size header must describe accessible memory. The internal step and frame setup establish the offsets and initialization. Linked checking binds the twelve direct edge offsets, argument construction and computed-time prologues on each target. These checks assume the ordinary platform loader maps the verified text as linked and the declared caller storage is exclusively borrowed.

Allowed peers make finite byte writes to ordinary memory outside code and both words. The x86-64 return slot and RISC-V return fetch are also protected. ARM64 and RISC-V return through the link register. The proofs preserve the nonvolatile register and stack frame and show no pending memory access after return. RISC-V is scoped to Linux user-mode ordinary RAM under the declared address translation and feature configuration, with compressed scalar instructions and landing pads disabled in the modeled path. The x86-64 ordinary-memory model uses mapped accessible canonical memory and relies on the core SysV convention even in the Windows core. Platform adapters and unwind metadata are checked by the platform build.

## Behavior and observations

| ISA | Earlier time | Equal or later | Leaf stack |
|---|---:|---:|---:|
| ARM64 | 7 instructions | 6 instructions | 0 bytes |
| x86-64 | 6 instructions | 5 instructions | 8 bytes including the return address |
| RISC-V | 6 instructions | 5 instructions | 0 bytes |

The deadline and proposed time are public inputs. The trace includes fetched instruction addresses and data accesses, and therefore reveals which branch retired. Architectural timing uses public instruction selection and the stated scalar timing model for loads, comparisons, branches, stores, status setup and return. Physical timing, speculation, cache state and caller invocation timing are outside the theorem. The caller must preserve the declared public-data policy when preparing and consuming these times.

## Theorems and trust inventory

| ISA | Expected requirements | Checked provider |
|---|---|---|
| ARM64 | [ARM64 statement](../../lean/Requirements/WakeAtARM64Equal.lean) | [ARM64 equal](../../lean/Proofs/WakeAtARM64Equal.lean) |
| x86-64 | [x86-64 statement](../../lean/Requirements/WakeAtX86_64Equal.lean) | [x86-64 equal](../../lean/Proofs/WakeAtX86_64Equal.lean) |
| RISC-V | [RISC-V statement](../../lean/Requirements/WakeAtRISCV64Equal.lean) | [RISC-V equal](../../lean/Proofs/WakeAtRISCV64Equal.lean) |

The ISA and toolchain revisions come from the repository's [.gitmodules](../../.gitmodules), [Lake manifest](../../lake-manifest.json) and [Lean pin](../../lean-toolchain). ARM64 fetches and decodes actual words in the pinned ARM model. The x86-64 model checks a six-instruction table, with an independently compared LLVM decoding of the linked bytes and the pinned x86 semantics for execution. RISC-V checks actual ELF fetch, pinned Sail decode and compressed expansion at the six sites and runs those scalar instruction constructors. The proof relies on these scoped instruction models, the pinned kernel and compiler, the platform assembler, linker and loader, and LLVM symbol, section and disassembly extraction.

The [expected verifier](../../verification/wake-at/check.py) checks the separate pinned statement and semantic import closure before allowing any WakeAt proof provider into its sandbox. It then checks the theorem type, audits the axiom dependencies and replays the proof in a fresh Lean kernel. The [linked checker](../../tests/verify/wake_at_linked_image.py) binds the checked image and call sites to the runner's SHA-256. The [receipt workflow](../../.github/workflows/wake-at-equal.yml) records the candidate and independent expected commits and runs the ordinary scenarios on each of the seven linked targets. Direct Linux vectors cover each ISA using unsigned boundary values, both branch outcomes, zero status and surrounding canaries. Their expected times come from the requirements table in the [vector harness](../../tests/runner/wake-at.c).
