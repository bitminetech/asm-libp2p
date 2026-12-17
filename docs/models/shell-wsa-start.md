# Winsock startup on Windows

## Source

The [pinned shell requirements](https://github.com/bitminetech/asm-libp2p/blob/adee78f1ef06febfb5524a5e0abbbcab87aa5de0/docs/reference/shell.md#function-libp2p_shell_wsa_start) and the [WSAStartup API](https://learn.microsoft.com/en-us/windows/win32/api/winsock/nf-winsock-wsastartup) define startup for a fresh shell context. The [reference](../../lean/Reference/ShellWsaStart.lean) issues the version request before it consumes a native result.

## Assumptions

- The environment supplies Windows 10 or later with Winsock 2.2, the native ABI, synchronous completion, native stack headroom and a loader that resolves WS2_32!WSAStartup through the checked import table. The named boundary starts at the system import thunk. It includes the thunk and native return. The API may clobber volatile registers, use its private runtime storage and write its temporary output and x86-64 home area.
- The caller supplies an exclusive fresh context, disjoint committed stack and the entry and return permissions. The model projects caller memory and one startup reference change. Concurrent calls on separate contexts must serialize their process-wide reference changes through Winsock. The process must avoid loader-lock reentry and callbacks into the borrowed context.
- The native operation completes without retaining the output address, creating pending work or calling back into this library. Successful negotiation on this profile supplies version 2.2. A successful caller owes one matching [WSACleanup](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/nf-winsock2-wsacleanup). Scheduling and internal API time remain external assumptions.
- The [ARM64 contract](../../lean/Models/ShellWsaStartARM64Contract.lean) and [x86-64 contract](../../lean/Models/ShellWsaStartX86_64Contract.lean) specify the registers, writable regions, code identity and all native responses. Native scratch, volatile registers and unspecified output bytes cannot determine the result. The stack includes the native call link slot and incoming return address on x86-64.

## Checks

- The proofs establish eligible API arguments, stack alignment and executable entry before considering any response. They verify each continuation for arbitrary 32-bit native results, including unspecified upper return bits. Only success writes the started word.
- The [binary checker](../../verification/shell-wsa-start/check-linked.py) verifies the instruction image, caller, native destination, thunk instructions, runtime relocations and import slot. It trusts LLVM object tools, the PE loader and the pinned ISA models. The test probe aliases the production entry in the linked loop executable.
