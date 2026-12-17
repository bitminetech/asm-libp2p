# Winsock cleanup on Windows

## Source

The [pinned shell requirements](https://github.com/bitminetech/asm-libp2p/blob/a8ffa72b6bfd4fd60902c3567acd61a4c907eebc/docs/reference/shell.md#function-libp2p_shell_wsa_end) and [WSACleanup](https://learn.microsoft.com/en-us/windows/win32/api/winsock2/nf-winsock2-wsacleanup) define the external operation. The [reference](../../lean/Reference/ShellWsaEnd.lean) makes a cleanup request only for a started context. We model a nonzero result as failure to release the reference.

## Assumptions

- The environment supplies Windows 10 or later with Winsock 2.2, synchronous completion, native stack headroom and a loader resolving WS2_32!WSACleanup. The native boundary includes the import thunk and native return. Native code may clobber volatile registers, use private runtime storage and write the x86-64 home area.
- The caller owns the context exclusively and serializes process reference changes. Final cleanup requires quiescence of all Winsock users since it can cancel outstanding operations. The caller avoids loader-lock reentry and callbacks into borrowed storage.
- The model projects caller memory and the process reference count. Native scheduling and runtime cost remain external. The [ARM64 contract](../../lean/Models/ShellWsaEndARM64Contract.lean) and [x86-64 contract](../../lean/Models/ShellWsaEndX86_64Contract.lean) define caller rights, register preservation, writable regions and native outcomes.

## Checks

- Each proof establishes either a complete inactive return or an aligned call to the API with a valid reference and a continuation for all native outcomes. Only success writes the started word.
- The [binary checker](../../verification/shell-wsa-end/check-linked.py) verifies the instruction image, caller, native destination, thunk instructions, runtime relocations and import slot. It trusts LLVM object tools, the PE loader and the pinned ISA models. The probe aliases the production entry in the linked loop executable.
