# Windows socket polling

## Source

The [pinned requirements](https://github.com/bitminetech/asm-libp2p/blob/18157afdbba5e05e725bfa96b933c8592180470b/docs/reference/shell.md#function-libp2p_shell_poll), [WSAPoll](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/nf-winsock2-wsapoll) and [Sleep](https://learn.microsoft.com/en-us/windows/win32/api/synchapi/nf-synchapi-sleep) define the interaction. The [reference](../../lean/Reference/ShellPollWindows.lean) reads returned events from bits 16 through 31 of the second little-endian word of each WSAPOLLFD.

## Assumptions

- Windows 10 or later supplies Winsock 2.2, synchronous WSAPoll and Sleep, native stack space and loader resolution of the checked imports. Each native boundary includes its import thunk and native return. The scheduler eventually runs the thread after any wait. Neither operation retains pointers or calls back into borrowed storage.
- The caller owns the array and output exclusively, holds socket references stable and supplies readable inputs. Each entry contains a socket at offset 0, requested events at 8, returned events at 10 and padding at 12. WSAPoll may update only returned events. Success reports their nonzero count. Failure reports SOCKET_ERROR and leaves those returned events unspecified. Sleep has no caller-visible memory effects outside native scratch.
- The [ARM64 contract](../../lean/Models/ShellPollWindowsARM64Contract.lean) and [x86-64 contract](../../lean/Models/ShellPollWindowsX86_64Contract.lean) allow arbitrary native volatile clobbers and x86-64 home space writes. Private runtime storage and timing are external. This wrapper makes no event-loop fairness or deadline guarantee.

## Checks

- The proof reaches WSAPoll with the original descriptors and inputs. For every permitted result it proves either a direct return or arrival at Sleep with the original timeout and a continuation for all permitted returns. Output and stack writes preserve the native descriptor result.
- The [linked check](../../verification/shell-poll/check-linked.py) binds the shell_wait caller, test alias, production image, both call targets, import thunks and slots. LLVM object tools, the PE loader, the two native contracts and pinned ISA models are trusted.
