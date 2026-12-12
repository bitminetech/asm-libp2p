# Native socket address construction

The models check how the portable address becomes a Linux, Windows, or macOS socket address.

## Source

The portable input uses the repository's [Address layout](../reference/node.md#type-address). The native result follows the reviewed OS headers below. The leaf supplies a 32-byte buffer with a 16- or 28-byte native record followed by zeroed room. The companion little-endian length word describes the record.

- Linux has a 16-bit family at offset zero and native families 2 and 10. [Linux v6.12 IPv4 header](https://github.com/torvalds/linux/blob/v6.12/include/uapi/linux/in.h), [IPv6 header](https://github.com/torvalds/linux/blob/v6.12/include/uapi/linux/in6.h), [family constants](https://github.com/torvalds/linux/blob/v6.12/include/linux/socket.h).
- macOS has a length byte and a family byte at offsets zero and one, and native families 2 and 30. [Darwin xnu-7195.81.3 IPv4 header](https://github.com/apple-oss-distributions/xnu/blob/xnu-7195.81.3/bsd/netinet/in.h), [IPv6 header](https://github.com/apple-oss-distributions/xnu/blob/xnu-7195.81.3/bsd/netinet6/in6.h), [family constants](https://github.com/apple-oss-distributions/xnu/blob/xnu-7195.81.3/bsd/sys/socket.h).
- Windows has a 16-bit family at offset zero and native families 2 and 23. [Windows SDK ws2def.h](https://github.com/microsoft/win32metadata/blob/v70.0.11-preview/generation/WinSDK/RecompiledIdlHeaders/shared/ws2def.h), [Windows SDK ws2ipdef.h](https://github.com/microsoft/win32metadata/blob/v70.0.11-preview/generation/WinSDK/RecompiledIdlHeaders/shared/ws2ipdef.h).

## Assumptions

The [function requirements](../reference/shell.md#function-libp2p_shell_sockaddr) give the three independent buffer extents and their ownership. The branch distinguishes exactly family 6 from all other values. No other input values affect control flow, footprints or status. The ordinary-memory timing model assumes the defined scalar integer, memory and control-transfer operations have data-independent latency for fixed public addresses, instruction path and architectural profile.

The caller establishes the fixed buffer extents, disjoint writable memory, executable return target and ABI entry state. Callers borrow the two output ranges and the input for the duration of the leaf. No OS resources or pending work are accessed. Finite peer activity in independently permitted disjoint storage leaves these borrows and the branch's public selector stable.

On Linux RV64 the ordinary user RAM profile fixes address translation, permissions and supported scalar extensions. The pinned linked symbol contains 112 bytes. A two-byte-aligned entry can cause Sail to load four bytes at the final compressed return. The executable backing therefore covers 114 bytes. Only the low two bytes enter decoding at that site. The exact image still covers the 112 linked instruction bytes. ARM64 retires 16 instructions on each path. x86-64 retires 17 for IPv4 and 19 for IPv6. Linux RV64 retires 22 for IPv4 and 24 for IPv6. The architectural timing statement treats the IPv6 selector, buffer and return addresses as public.

## Statements and replay

- [Portable reference](../../lean/Reference/ShellSockaddr.lean) defines native family, network-order port, address placement and returned length for all three layouts.
- [ARM64 requirements](../../lean/Requirements/ShellSockaddrARM64Equal.lean), [x86-64 requirements](../../lean/Requirements/ShellSockaddrX86_64Equal.lean) and [Linux RV64 requirements](../../lean/Requirements/ShellSockaddrRISCV64Equal.lean) state the reference, ABI, memory, termination, effects, observations, timing and disjoint scheduling claims. The ISA models encode the instruction images, and the proofs use actual decoder and execution steps.
- [ARM64 proofs](../../lean/Proofs/ShellSockaddrARM64Equal.lean), [x86-64 proofs](../../lean/Proofs/ShellSockaddrX86_64Equal.lean) and [Linux RV64 proof](../../lean/Proofs/ShellSockaddrRISCV64Equal.lean) instantiate the common `Equal` record for all seven targets.
- [Pinned replay](../../tests/verification/check-shell-sockaddr-pinned.py) checks the statement, reviewed import closure, allowed axioms and a fresh kernel replay. The [linked runner checker](../../tests/runner/check_shell_sockaddr_linked_images.py) verifies each executable's complete leaf image and records its SHA-256 digest.
