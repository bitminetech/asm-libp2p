# Shell poll events

The [shell requirements](../reference/shell.md#function-libp2p_shell_poll_events) establish the array extent independently of the public index. The [reference](../../lean/Reference/ShellPollEvents.lean) selects the native halfword at the indexed record and zero-extends it to a little-endian output word. Its [arithmetic proof](../../lean/Proofs/ShellPollEventsReference.lean) bounds both bytes inside the record array and proves the effective address is nonwrapping and halfword-aligned.

- Linux and macOS use eight-byte `pollfd` records with `revents` at offset six. The public field definitions come from the pinned Linux and Darwin headers. [Linux v6.12 poll.h](https://github.com/torvalds/linux/blob/v6.12/include/uapi/asm-generic/poll.h), [Darwin xnu-7195.81.3 poll.h](https://github.com/apple-oss-distributions/xnu/blob/xnu-7195.81.3/bsd/sys/poll.h).
- Windows uses sixteen-byte `WSAPOLLFD` records with `revents` at offset ten. The Win64 socket descriptor occupies eight bytes and each following event field occupies two bytes. The linked Windows runner checks record size and offset against the build's Winsock headers. [Pinned Windows SDK WinSock2.h](https://github.com/microsoft/win32metadata/blob/v70.0.11-preview/generation/WinSDK/RecompiledIdlHeaders/um/WinSock2.h#L1490-L1496), [Microsoft WSAPOLLFD definition](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/ns-winsock2-wsapollfd).

The caller owns the array and makes the selected field available to read. A completed poll operation may have produced the field. The leaf returns status zero, retains no pointer, and performs no resource transfer or OS call. The routine writes eight output bytes. Native padding, neighboring records and the old output bytes play no role in the reference result.

The trace records the fetched instructions and data address and width. The layout, array, index, output and return addresses and the index value are public. Registers covered by the call boundary, untouched memory and permissions retain their values. The x86-64 return reads the protected return word and advances the stack pointer by eight bytes. Peer byte writes may run between any instructions when they stay outside the borrowed index, selected halfword, output, code and applicable return storage. RV64 additionally checks physical disjointness through the ordinary Linux RAM mapping and protects the executable fetch extent. The architectural timing guarantee assumes data-independent latency for the listed scalar operations under the stated ordinary-memory model.

## Executable models

- [ARM64 images](../../lean/Models/ShellPollEventsARM64.lean) and [equal statements](../../lean/Requirements/ShellPollEventsARM64Equal.lean).
- [x86-64 images](../../lean/Models/ShellPollEventsX86_64.lean) and [equal statements](../../lean/Requirements/ShellPollEventsX86_64Equal.lean).
- [RV64 image](../../lean/Models/ShellPollEventsRISCV64.lean), [Linux RAM boundary](../../lean/Models/ShellPollEventsRISCV64Call.lean) and [equal statement](../../lean/Requirements/ShellPollEventsRISCV64Equal.lean).

The [receipt workflow](../../.github/workflows/shell-poll-events-equal.yml) checks the theorem and dependencies against the pinned checkout, replays the theorem in a fresh kernel, compares each linked function with the reviewed image, and runs native or emulated boundary vectors. The runner validates native stride and offset, checks output guards and compares the complete input array after every call.
