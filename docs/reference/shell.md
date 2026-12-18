# Shell

TCP and UDP sockets, clock, random bytes.

## Contents

### Functions

- [`libp2p_shell_size`](#function-libp2p_shell_size): gives the bytes of a shell context.
- [`libp2p_shell_init`](#function-libp2p_shell_init): builds a shell context.
- [`libp2p_shell_listen`](#function-libp2p_shell_listen): opens a listening socket.
- [`libp2p_shell_bind`](#function-libp2p_shell_bind): opens a bound UDP socket.
- [`libp2p_shell_perform`](#function-libp2p_shell_perform): performs the shell actions of a step.
- [`libp2p_shell_wait`](#function-libp2p_shell_wait): waits for socket activity.
- [`libp2p_shell_close`](#function-libp2p_shell_close): closes every socket.
- [`libp2p_shell_clock`](#function-libp2p_shell_clock): reads the time and random bytes.
- [`libp2p_shell_sockaddr`](#function-libp2p_shell_sockaddr): builds a native socket address.
- [`libp2p_shell_address`](#function-libp2p_shell_address): reads a native socket address.
- [`libp2p_shell_layout`](#function-libp2p_shell_layout): checks the parameters and lays out a context.
- [`libp2p_shell_entry`](#function-libp2p_shell_entry): finds the entry of a connection.
- [`libp2p_shell_event`](#function-libp2p_shell_event): adds an event.
- [`libp2p_shell_room`](#function-libp2p_shell_room): gives the room of an event list.
- [`libp2p_shell_conn_event`](#function-libp2p_shell_conn_event): adds an event of a connection.
- [`libp2p_shell_drop`](#function-libp2p_shell_drop): closes the socket of a connection.
- [`libp2p_shell_flush`](#function-libp2p_shell_flush): writes the send buffer of a connection.
- [`libp2p_shell_move`](#function-libp2p_shell_move): moves bytes down.
- [`libp2p_shell_move_any`](#function-libp2p_shell_move_any): copies bytes.
- [`libp2p_shell_accept`](#function-libp2p_shell_accept): accepts one connection.
- [`libp2p_shell_poll_set`](#function-libp2p_shell_poll_set): writes one poll entry.
- [`libp2p_shell_poll_events`](#function-libp2p_shell_poll_events): reads the events of a poll entry.
- [`libp2p_shell_fcntl`](#function-libp2p_shell_fcntl): calls fcntl.
- [`libp2p_shell_prepare`](#function-libp2p_shell_prepare): prepares a socket.
- [`libp2p_shell_socket`](#function-libp2p_shell_socket): opens a socket.
- [`libp2p_shell_accept_one`](#function-libp2p_shell_accept_one): accepts a socket.
- [`libp2p_shell_wsa_start`](#function-libp2p_shell_wsa_start): starts Winsock.
- [`libp2p_shell_wsa_end`](#function-libp2p_shell_wsa_end): stops Winsock.
- [`libp2p_shell_nonblock`](#function-libp2p_shell_nonblock): makes a socket non-blocking.
- [`libp2p_shell_poll`](#function-libp2p_shell_poll): waits with WSAPoll.
- [`libp2p_shell_udp_read`](#function-libp2p_shell_udp_read): reads the datagrams of a UDP socket.
- [`libp2p_shell_udp_socket`](#function-libp2p_shell_udp_socket): opens a non-blocking UDP socket.
- [`libp2p_shell_no_connreset`](#function-libp2p_shell_no_connreset): turns off WSAECONNRESET on a UDP socket.

### Types

- [`ShellParams`](#type-shellparams): the parameters of a shell context.
- [`ShellContext`](#type-shellcontext): the sockets of the shell.
- [`ShellEntry`](#type-shellentry): the socket of one connection.
- [`ListenResult`](#type-listenresult): the outcome of `libp2p_shell_listen`.
- [`BindResult`](#type-bindresult): the outcome of `libp2p_shell_bind`.

### Constants

- `LIBP2P_OS_ERROR`: status 8: an OS call failed.
- `LIBP2P_SHELL_ACCEPTING`: accepted sockets that may wait for ADOPT.
- `LIBP2P_RECEIVE_MAX`: bytes of one RECEIVED event.
- `LIBP2P_SH_MAX_UDP`: UDP sockets of a context, at most.
- `LIBP2P_UDP_RECEIVE`: bytes of the largest datagram the shell reads.
- `LIBP2P_UDP_BUFFER`: the send and receive buffer bytes a UDP socket asks for.

## Spec

- Document: ARCHITECTURE.md section 2 (core and shell) and section 6 (actions and events).
- Section: the shell of this library: TCP and UDP sockets, the clock and random bytes, for Linux (system calls), macOS (libSystem) and Windows (Winsock 2, kernel32, bcrypt).

## OS calls

| OS | Calls | Requirements |
|---|---|---|
| Linux | System calls `socket`, `setsockopt`, `getsockopt`, `bind`, `listen`, `getsockname`, `connect`, `accept4`, `sendto`, `recvfrom`, `ppoll`, `close`, `clock_gettime`, `getrandom` | Linux 3.17 or later, for `getrandom`. Numbers and layouts from the kernel uapi headers of each ISA, as in Debian trixie |
| macOS | libSystem functions of the `# uses` lines in [platform/deps.sh](../../platform/deps.sh) | macOS 11.0 or later |
| Windows | Winsock 2.2, `Sleep`, `QueryPerformanceCounter`, `QueryPerformanceFrequency`, `GetSystemTimeAsFileTime`, `BCryptGenRandom` | Windows 10 or later |

- Floating point: IEEE 754 binary64, round to nearest even, no flush to zero: the default of each OS.
- The OS calls use their own native stack, beyond the stack limit of the library's functions.

## Function `libp2p_shell_size`

Gives the bytes of a shell context for its parameters.

### Signature

```
libp2p_shell_size(params, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `params` | input | [`ShellParams`](#type-shellparams) |
| `size` | output | u64 |

### Caller must

- Provide a readable 16-byte `params` buffer and a writable 8-byte `size` buffer. Both start at 8-byte-aligned addresses. The output is disjoint from the input, code, constants and stack.
- Keep the input unchanged during the call and hold exclusive access to the output. Concurrent calls may share the read-only input and have separate outputs and stacks.
- Treat both parameter words, argument addresses and the result as public. The caller is responsible for preparing and invoking the call, and using its results, without exposing unrelated secret data.

### Returns

- `LIBP2P_OK` (0): `size` holds the bytes as a little-endian u64.
- `LIBP2P_INVALID_CONFIG` (2): `capacity` is outside 1 to 65536 inclusive, or `buffer` is outside 4096 to 2^30 inclusive. The output retains its entry bytes.

### Function does

- Checks both unsigned little-endian words, including all out-of-range values.
- Adds 136 fixed bytes, 16 eight-byte accepted socket slots, the poll array, and one entry for each connection.
- Reserves 16 bytes per poll slot on Linux, macOS and Windows. Each context reserves four listening slots, four UDP slots, 16 accepted slots and `capacity` connection slots.
- Uses a per-connection entry stride of 32 plus `buffer` rounded up to a multiple of eight. The total is `264 + 16 * (24 + capacity) + capacity * (32 + 8 * ((buffer + 7) / 8))`, with integer division.

### Function never

- Writes more than `size` and its own stack, or reads the old contents of `size`.
- Makes an OS call, allocates resources, publishes an action, or retains either pointer.

### Limits

- Stack of its own: 8 bytes on x86-64, including the return address, and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L2.
- Symbol: `libp2p_shell_size` (`_libp2p_shell_size` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `params`, `size`.

### Proof claims

- ARM64 Linux, macOS and Windows, ordinary user-memory leaf under the
  core ABI. [Expected `equal` statement](../../lean/Requirements/ShellSizeARM64Equal.lean)
  and [theorem](../../lean/Proofs/ShellSizeARM64Equal.lean). The
  [model and trust inventory](../models/shell-size.md) describe the profile.
  The caller supplies
  mapped readable input, writable exclusive output, a directly callable
  loaded image, and an aligned executable return target outside the leaf.
  The OS and loader establish the ordinary little-endian user-memory
  profile and map the recorded executable image without text fixups.
- x86-64 Linux, macOS and Windows, ordinary user-memory leaf under the
  core ABI. [Expected `equal` statement](../../lean/Requirements/ShellSizeX86_64Equal.lean)
  and [theorem](../../lean/Proofs/ShellSizeX86_64Equal.lean). The caller supplies
  mapped and aligned buffers and a readable stack return word. The OS and
  loader establish the recorded executable image and ordinary memory,
  with no text fixups.
- The A64 timing model assumes data-independent scalar ALU latency, including
  MADD. Fetched addresses, data addresses, status, and any output bytes are
  determined by the public call. The model permits peer writes to owned
  addresses disjoint from the input, output, and code. It has no blocking
  operation, pending OS access, or acquired resource.

## Function `libp2p_shell_init`

Builds a shell context with no sockets.

### Signature

```
libp2p_shell_init(params, context) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `params` | input | [`ShellParams`](#type-shellparams) |
| `context` | output | [`ShellContext`](#type-shellcontext) |

### Returns

- `LIBP2P_OK`: The context is ready.
- `LIBP2P_INVALID_CONFIG`: As `libp2p_shell_size`.
- `LIBP2P_BUFFER_TOO_SMALL`: The `size` field of the context is below what `libp2p_shell_size` gives.
- `LIBP2P_OS_ERROR`: Windows: WSAStartup failed.

### Caller must

- Supply a readable 16-byte ShellParams and a fresh, exclusively borrowed ShellContext. Align both buffers to eight bytes. Provide at least the eight-byte size header and set it to the actual accessible length. Keep the buffers separate from each other, code, return storage and the reserved stack.
- Pass no live sockets or Winsock reference in the output. On Windows, supply the synchronous WSAStartup service described in the [model](../models/shell-init.md).
- Pass the `max_connections` and `send_window` of the node config, or more.

### Function does

- Computes the six layout words in a private stack buffer, then checks the supplied context size before writing any context field.
- Writes the fixed fields and marks every socket unused: listening, UDP, accepted and connection sockets.
- Windows: starts Winsock 2.2, and records that it did.
- Clears the startup flag before the Windows call. A successful Windows result transfers one startup reference to the context. Release it with shell close. Invalid configuration and insufficient space leave the context intact. A Windows startup failure acquires no reference and the caller must discard the output.

### Function never

- Writes more than the context and its own stack.

### Limits

- Including return addresses and the layout call, reserve 72 bytes on x86-64, 80 on ARM64 and 64 on RISC-V. On Windows, reserve 536 bytes on x86-64 and 528 on ARM64 for the deepest call path through the Winsock wrapper. Native implementation and asynchronous stack requirements are additional.
- At most 393,420 modeled instructions and OS transitions, including the layout and startup wrappers. The bound excludes the internals of WSAStartup.

### ABI

- Role: L2.
- Symbol: `libp2p_shell_init` (`_libp2p_shell_init` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `params`, `context`.

### Reference

The [Lean reference](../../lean/Reference/ShellInit.lean) implements the [pinned initialization requirements](https://github.com/bitminetech/asm-libp2p/blob/d0ff6e92dff7c1c3531a133f8938891b699d8ea1/docs/reference/shell.md#function-libp2p_shell_init) and uses the checked layout and Winsock startup specifications. See the [model and trust boundary](../models/shell-init.md).

### Proofs

- [Libp2p.ShellInit.X86_64.POSIX.equal](../../lean/Requirements/ShellInitX86_64POSIXEqual.lean) covers Linux and macOS on X86_64.
- [Libp2p.ShellInit.X86_64.Windows.equal](../../lean/Requirements/ShellInitX86_64WindowsEqual.lean) covers Windows on X86_64.
- [Libp2p.ShellInit.ARM64.POSIX.equal](../../lean/Requirements/ShellInitARM64POSIXEqual.lean) covers Linux and macOS on ARM64.
- [Libp2p.ShellInit.ARM64.Windows.equal](../../lean/Requirements/ShellInitARM64WindowsEqual.lean) covers Windows on ARM64.
- [Libp2p.ShellInit.RISCV64.equal](../../lean/Requirements/ShellInitRISCV64Equal.lean) covers Linux on RISCV64.

### Test vectors

The [reference vectors](../../verification/shell-init/ReferenceVectors.lean) and [linked probe](../../tests/shell/loop.c) use 512 cases covering invalid configurations, short and oversized contexts, rounding and preservation of unused bytes. The Lean cases include startup failures.

## Function `libp2p_shell_listen`

Opens a TCP socket that listens on an address.

### Signature

```
libp2p_shell_listen(context, addr, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | resource context | [`ShellContext`](#type-shellcontext) |
| `addr` | input | [`Address`](node.md#type-address); port 0: any |
| `result` | output | [`ListenResult`](#type-listenresult) |

### Before calling

- Supply an aligned address with family 4 or 6 and a port in the range 0 through 65535. Use distinct storage for the address, context and 40-byte result. The listener count must be at most four. Follow the [socket and memory conditions](../models/shell-listen.md).

### Returns

- The function returns status 0. Check the first result word for an OS error before using the bound address. On error the remaining four words are zero.

### Function does

- If all four slots are occupied, report EINVAL on Linux and macOS or WSAEINVAL on Windows without opening a socket.
- Open a nonblocking TCP socket. Linux sets SOCK_NONBLOCK and SOCK_CLOEXEC at creation. On macOS the socket helper also sets FD_CLOEXEC and SO_NOSIGPIPE.
- Request SO_REUSEADDR on Linux and macOS or SO_EXCLUSIVEADDRUSE on Windows, then IPV6_V6ONLY for IPv6. These options are best effort.
- Bind the socket, listen with a backlog of 1024 and read back the local address, including the port the OS chose when the requested port was zero. If any of those calls fails, save the OS error and close the socket.
- Install the socket in the next slot and increment the listener count.

### Limits

- The function uses 304 bytes on x86-64 including the return address, 256 bytes on macOS ARM64 and 208 bytes on Linux ARM64, Windows ARM64 and Linux RISC-V. Nested calls require additional stack space.

### ABI

- Role: L2.
- Symbol: `libp2p_shell_listen` (`_libp2p_shell_listen` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`, `addr`, `result`.

## Function `libp2p_shell_bind`

Opens a UDP socket bound to an address, for QUIC.

### Signature

```
libp2p_shell_bind(context, addr, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | resource context | [`ShellContext`](#type-shellcontext) |
| `addr` | input | [`Address`](node.md#type-address); port 0: any |
| `result` | output | [`BindResult`](#type-bindresult) |

### Before calling

- Supply an aligned address with family 4 or 6 and a port in the range 0 through 65535. Use distinct storage for the address, context and 48-byte result. The UDP count must be at most four. Follow the [socket and memory conditions](../models/shell-bind.md).

### Returns

- The function returns status 0. Check the first result word for an OS error before using the socket ID and bound address. On error the remaining five words are zero.

### Function does

- If all four slots are occupied, report EINVAL on Linux and macOS or WSAEINVAL on Windows without opening a socket.
- Open a nonblocking UDP socket. Linux sets SOCK_NONBLOCK and SOCK_CLOEXEC at creation. On macOS the socket helper also sets FD_CLOEXEC and SO_NOSIGPIPE. On Windows the helper requests suppression of UDP connection resets.
- Request IPV6_V6ONLY for IPv6, then request four MiB each for receive and send buffers. These options are best effort.
- Bind the socket and read back the local address, including the port the OS chose when the requested port was zero. On either failure save the OS error and close the socket.
- Install the socket in the next slot and increment the UDP count. DIAL, DATAGRAM and SEND_DATAGRAM use the slot index as the socket ID.

### Limits

- The function uses 304 bytes on x86-64 including the return address, 256 bytes on macOS ARM64 and 208 bytes on Linux ARM64, Windows ARM64 and Linux RISC-V. Nested calls require additional stack space.

### ABI

- Role: L2.
- Symbol: `libp2p_shell_bind` (`_libp2p_shell_bind` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`, `addr`, `result`.

## Function `libp2p_shell_perform`

Performs the shell actions of a step, in order.

### Signature

```
libp2p_shell_perform(context, actions, events) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | resource context | [`ShellContext`](#type-shellcontext) |
| `actions` | input | [`ByteList`](node.md#type-bytelist) of [`Action`](node.md#type-action) values |
| `events` | output | [`ByteList`](node.md#type-bytelist) of [`Event`](node.md#type-event) values |

### Returns

- `LIBP2P_OK`: The actions are done; results known at once are events.

### Caller must

- Pass the action list of `libp2p_step`, before the next step.
- Keep room in the event list for the results.

### Function does

- DIAL: opens a non-blocking socket with TCP_NODELAY and connects; gives CONNECTED when it connects at once, DIAL_FAILED with the OS error when it fails, and nothing while it is in progress.
- ADOPT: binds the accepted socket of the token to the connection; REFUSE: closes it.
- SEND: adds the bytes to the send buffer of the connection and writes what the socket takes: SENT; bytes past the buffer close the connection with CLOSED and EINVAL.
- CLOSE: closes the socket and gives CLOSED, also when the shell holds no socket for the handle.
- SEND_DATAGRAM: `sendto` on the UDP socket of its ID, without blocking; a datagram the OS does not take is lost, as UDP allows, and QUIC sends it again.
- Skips the other action kinds: they are for the application.

### Limits

- Stack of its own: 304 bytes on Linux x86-64, 256 bytes on Linux ARM64, 272 bytes on Linux RISC-V, 304 bytes on macOS x86-64, 256 bytes on macOS ARM64, 304 bytes on Windows x86-64, 256 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `libp2p_shell_perform` (`_libp2p_shell_perform` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`, `actions`, `events`.

## Function `libp2p_shell_wait`

Waits for socket activity and gives events.

### Signature

```
libp2p_shell_wait(context, timeout, events) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | resource context | [`ShellContext`](#type-shellcontext) |
| `timeout` | input | u64: ms |
| `events` | output | [`ByteList`](node.md#type-bytelist) of [`Event`](node.md#type-event) values |

### Returns

- `LIBP2P_OK`: The wait ended; the events tell what happened.

### Function does

- Waits up to the timeout, at most 2^31 - 1 ms on macOS and Windows, with ppoll, poll or WSAPoll, on the listening, UDP and connection sockets in one call.
- ACCEPTED for each new connection, while fewer than 16 wait for ADOPT and the event list has room; others stay in the backlog.
- CONNECTED or DIAL_FAILED (with SO_ERROR) when a dial ends.
- SENT as buffered bytes go out.
- RECEIVED with what a socket holds: at most `LIBP2P_RECEIVE_MAX` bytes and the room of the event list.
- CLOSED when the peer closes a socket (error 0) or it fails (the OS error).
- DATAGRAM for each datagram a UDP socket holds (`libp2p_shell_udp_read`), while the event list has room.
- Windows: sleeps the timeout when WSAPoll fails, as it does with no socket.

### Limits

- Stack of its own: 304 bytes on Linux x86-64, 256 bytes on Linux ARM64, 272 bytes on Linux RISC-V, 304 bytes on macOS x86-64, 256 bytes on macOS ARM64, 304 bytes on Windows x86-64, 256 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L2.
- Symbol: `libp2p_shell_wait` (`_libp2p_shell_wait` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`, `timeout`, `events`.

## Function `libp2p_shell_close`

Closes every socket of a context.

### Signature

```
libp2p_shell_close(context) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | resource context | [`ShellContext`](#type-shellcontext) |

### Before calling

- Supply an exclusively owned, eight-byte aligned context initialized by shell_init. Stop concurrent operations and unregister callbacks. Unused socket slots must contain the all-ones sentinel. Each live socket must have a distinct handle and meet the [close service conditions](../models/shell-close.md).
- Keep the entire context separate from code, return storage and the reserved stack.

### Returns

- `LIBP2P_OK` after retiring every socket. This status reports socket retirement only. On Windows, a retained startup flag means cleanup failed. Preserve the context and call close again to retry cleanup.

### Function does

- Clears the listener and UDP counts, retires the four listener slots, four UDP slots, sixteen pending accepts and each connection in order. Resets each connection state to zero. Leaves handles, send lengths and buffered bytes intact.
- Attempts Winsock cleanup once if the context owns a startup reference. Only successful cleanup clears that ownership.

### Limits

- The frame occupies 48 bytes on ARM64, 64 on RISC-V and 80 on x86-64 including its incoming return address. Reserve another eight bytes on x86-64 for an outgoing call. Provide space for native services and the Windows cleanup wrapper in addition.

### ABI

- Role: L2.
- Symbol: `libp2p_shell_close` (`_libp2p_shell_close` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`.

## Function `libp2p_shell_clock`

Reads the monotonic time, the Unix time and 32 random bytes.

### Signature

```
libp2p_shell_clock(tick) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `tick` | output | [`Tick`](node.md#type-tick) |

### Returns

- `LIBP2P_OK`: `tick` holds the time and the bytes.
- `LIBP2P_OS_ERROR`: The clock or the random source failed.

### Caller must

- Provide an exclusive, writable and readable 56-byte Tick at an eight-byte-aligned address. Keep it separate from code, stack, return storage and other live objects.
- Provide the synchronous [clock and entropy services](../models/shell-clock.md). Discard the whole output on failure. Protect the entropy bytes even on a failed call.

### Function does

- Writes the monotonic time in ms and in microseconds, from one reading of the clock, and the Unix time in seconds.
- Linux: `clock_gettime` of CLOCK_MONOTONIC and of CLOCK_REALTIME, and `getrandom`.
- macOS: `clock_gettime_nsec_np` of CLOCK_MONOTONIC and of CLOCK_REALTIME, and `getentropy`.
- Windows: `QueryPerformanceCounter` over `QueryPerformanceFrequency`, `GetSystemTimeAsFileTime`, and `BCryptGenRandom` with the system RNG.
- Writes entropy last. A short read, a failed native operation or a zero Darwin clock result returns `LIBP2P_OS_ERROR`. The function leaves no pending work.

### Function never

- Writes more than `tick` and its own stack.

### Limits

- Linux uses no stack on ARM64 or RISC-V and eight bytes on x86-64. Darwin and Windows use 32 bytes on ARM64 and 56 bytes on x86-64. These bounds count return addresses and the space reserved for native calls. Native callees use additional stack.
- At most 53 retired instructions and OS transitions combined, excluding the internals of native calls. No retry loop.

### ABI

- Role: L2.
- Symbol: `libp2p_shell_clock` (`_libp2p_shell_clock` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `tick`.

### Reference

The [Lean reference](../../lean/Reference/ShellClock.lean) follows the [pinned boundary requirements](https://github.com/bitminetech/asm-libp2p/blob/ef18adfcf06b64b6d4a87d8aaa19a4b94d2061ae/docs/reference/shell.md#function-libp2p_shell_clock). The [model](../models/shell-clock.md) records the OS and caller assumptions.

### Proofs

- [Libp2p.ShellClock.X86_64.Linux.equal](../../lean/Requirements/ShellClockX86_64LinuxEqual.lean) covers Linux on X86_64.
- [Libp2p.ShellClock.X86_64.MacOS.equal](../../lean/Requirements/ShellClockX86_64MacOSEqual.lean) covers macOS on X86_64.
- [Libp2p.ShellClock.X86_64.Windows.equal](../../lean/Requirements/ShellClockX86_64WindowsEqual.lean) covers Windows on X86_64.
- [Libp2p.ShellClock.ARM64.Linux.equal](../../lean/Requirements/ShellClockARM64LinuxEqual.lean) covers Linux on ARM64.
- [Libp2p.ShellClock.ARM64.MacOS.equal](../../lean/Requirements/ShellClockARM64MacOSEqual.lean) covers macOS on ARM64.
- [Libp2p.ShellClock.ARM64.Windows.equal](../../lean/Requirements/ShellClockARM64WindowsEqual.lean) covers Windows on ARM64.
- [Libp2p.ShellClock.RISCV64.equal](../../lean/Requirements/ShellClockRISCV64Equal.lean) covers Linux on RISCV64.

### Test vectors

The [Lean vectors](../../verification/shell-clock/ReferenceVectors.lean) cover 2,048 samples per OS, including failed reads, partial entropy, conversion remainders, high return bits and counters whose scaling requires more than 64 bits. The [native probe](../../tests/shell/loop.c) checks 512 successive ticks for stack-adjacent buffer damage, timestamp order, unit conversion and a nonzero epoch.

## Function `libp2p_shell_sockaddr`

Builds a native socket address and writes its length.

### Signature

```
libp2p_shell_sockaddr(addr, sockaddr, length) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `addr` | input | 32-byte [Address](node.md#type-address) field layout |
| `sockaddr` | output | 32 writable bytes for a native socket address |
| `length` | output | One little-endian u64 |

### Caller must

- Establish the fixed readable input extent and both fixed writable output extents independently. Every base is eight-byte aligned and its extent fits without address wrap. Both outputs are exclusively borrowed and disjoint from each other, the input, executable code and the callee's stack and return storage.
- Keep the input, callable code and return storage stable while borrowed. Peers may access independently permitted disjoint storage and resources. The leaf has no retained borrows.
- Treat the effective address family, pointer addresses and return target as public. The port and relevant IP bytes may be disclosed through the caller-owned native address. The caller controls disclosure at invocation and on later use of the outputs.

### Function does

- Use IPv6 for exactly the little-endian u64 family value 6. Other values use IPv4, including noncanonical families from a 32-byte input. Use the low 16 bits of the port word. This fixed-width conversion gives defined results for arbitrary input bytes.
- Write the OS-native family and big-endian port. For IPv4, copy four IP bytes to offsets 4–7 and clear offsets 8–31. For IPv6, copy sixteen IP bytes to offsets 8–23 and clear offsets 4–7 and 24–31. This initializes the flow information, scope ID, IPv4 padding and remaining room.
- Set the first byte to 16 or 28 and write the family in the second byte on macOS. Linux and Windows use a two-byte little-endian family at offsets 0–1.
- Write length 16 for IPv4 or 28 for IPv6. Return status zero for either result.

### Function never

- Call another function or the OS, retain an argument, publish an action or change resource ownership.
- Read previous output contents, read or write outside its declared extents and ABI return storage, or modify input bytes.

### Limits

At most 24 instructions in the longest target path. The leaf allocates zero private stack bytes. On x86-64, return consumes the existing eight-byte return slot.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_sockaddr`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `addr`, `sockaddr`, `length`.

### Reference

[Native record reference](../../lean/Reference/ShellSockaddr.lean) and [native layout assumptions](../models/shell-sockaddr.md).

## Function `libp2p_shell_address`

Decodes one native IPv4 or IPv6 socket address into a portable address.

### Signature

```
libp2p_shell_address(sockaddr, length, addr) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `sockaddr` | input | Native socket-address bytes with an independently established extent |
| `length` | input | One little-endian u32 containing the accessible extent of `sockaddr` |
| `addr` | output | One 32-byte [Address](node.md#type-address) |

### Caller must

- Supply eight-byte-aligned bases, a readable four-byte length word and a writable 32-byte output. Establish the indicated native input extent independently of its bytes, without address wrap. An extent of zero grants no native byte access.
- Keep the borrows, code and return storage stable through return. The output is disjoint from the inputs, code and stack. Peers may access independently permitted disjoint storage.
- Treat the extent, native header, IPv4-mapped classification, buffer addresses and return target as public. The port and IP may be disclosed through the portable output.
- The shell's four call sites use successful IP socket operations with the OS-reported length and the initialized native record in their 128-byte scratch. The OS provides the native record extent and a matching header. These calls return zero before the callers publish their outcomes.

### Function does

- Read the length before touching the native record. Only exact lengths of 16 and 28 select the IPv4 and IPv6 layout, respectively.
- Validate the matching two-byte native family prefix. macOS requires the native record length byte and family byte at offsets zero and one. Linux and Windows require the little-endian native family at offset zero.
- Decode the big-endian two-byte port at offset two into a little-endian u64. Copy IPv4 bytes from offsets 4–7 and IPv6 bytes from offsets 8–23. Normalize exactly the IPv6 prefix of ten zero bytes followed by two `ff` bytes to family 4 with the last four address bytes. Zero the twelve remaining portable IP bytes in either IPv4 case.
- Write the full 32-byte portable Address and return zero. Any unsupported length or mismatched header returns status 2 with the complete output unchanged. A rejected length causes no native buffer read. A mismatched header causes no read beyond the prefix.

### Limits

The leaf allocates zero private stack bytes. An x86-64 return consumes the existing eight-byte return slot.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_address`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `sockaddr`, `length`, `addr`.

### Reference

[Native decoder reference](../../lean/Reference/ShellAddress.lean) and [native layout assumptions](../models/shell-address.md).

## Function `libp2p_shell_layout`

Computes the allocation size and offsets used by [shell initialization](#function-libp2p_shell_init).

### Signature

```
libp2p_shell_layout(params, layout) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `params` | input | Readable 16-byte [`ShellParams`](#type-shellparams) |
| `layout` | output | Writable 48-byte buffer of six little-endian u64 words |

### Returns

- `LIBP2P_OK` (0) means all six words were written.
- `LIBP2P_INVALID_CONFIG` (2) leaves the entire output unchanged. This occurs when capacity falls outside 1 through 65,536 or the buffer size falls outside 4,096 through 2^30 bytes.

### Caller must

- Supply 8-byte-aligned, disjoint buffers in ordinary memory. Keep the input stable and grant exclusive access to the output through return. Keep the output separate from code and saved return state.
- Treat the arguments, parameter words and result as public. Concurrent calls may share the read-only input if their outputs and stacks are separate.

### Function does

- Computes the allocation using the [shell size formula](#function-libp2p_shell_size).
- Writes the following words on success. All offsets and sizes are in bytes.

| Offset | Value |
|---|---|
| 0 | Total allocation, equal to the entry array offset plus capacity times entry stride |
| 8 | Connection capacity |
| 16 | Buffer size rounded up to a multiple of eight |
| 24 | Entry stride, equal to 32 plus the rounded buffer size |
| 32 | Poll array offset, fixed at 264 |
| 40 | Entry array offset, equal to 264 + 16 × (24 + capacity) |

### Function never

- Reads the old output, writes outside the output, retains either pointer, acquires a resource or calls the OS.

### Limits

- Uses eight stack bytes on x86-64 for the return address and zero on ARM64 and RISC-V.
- Executes at most 28 instructions on x86-64 and ARM64 and 27 on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_layout`, local to the shell object.
- Convention: section 6 core ABI.
- Argument order: `params`, `layout`.

### Reference

- The [Lean reference](../../lean/Reference/ShellLayout.lean) uses the [pinned shell requirements](https://github.com/bitminetech/asm-libp2p/blob/98668fccf42b7c3fa3ec924bd3aafa38f1dd6f3c/docs/reference/shell.md#function-libp2p_shell_size). The [arithmetic proof](../../lean/Proofs/ShellLayoutReference.lean) relates the output words to those allocation and alignment rules.

### Proofs

- [Libp2p.ShellLayout.X86_64.equal](../../lean/Requirements/ShellLayoutX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ShellLayout.ARM64.equal](../../lean/Requirements/ShellLayoutARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ShellLayout.RISCV64.equal](../../lean/Requirements/ShellLayoutRISCV64Equal.lean) covers Linux.
- The loader supplies a stable executable image and return target. RISC-V also requires the two bytes following the image to be fetchable. The timing claims assume fixed-latency scalar arithmetic, including multiplication. The public trace includes fetch and data addresses.

### Test vectors

- [Lean vectors](../../verification/shell-layout/ReferenceVectors.lean) and [shell probes](../../tests/shell/loop.c) cover 105 parameter pairs, including each rounding residue, both ends of each permitted range, invalid parameters and full-width unsigned inputs.

## Function `libp2p_shell_entry`

Resolves the slot index in a connection handle to a byte offset within the shell context.

### Signature

```
libp2p_shell_entry(context, handle, offset) -> status
```

| Name | Role | Type |
|---|---|---|
| `context` | input | Opaque native [`ShellContext`](#type-shellcontext), successfully initialized and still open |
| `handle` | input | Readable 8-byte little-endian [`Handle`](node.md#type-handle) buffer |
| `offset` | output | Writable 8-byte little-endian buffer |

All three arguments are 8-byte aligned. The caller owns the context and supplies a live allocation whose extent covers the initialized native layout. The output range is disjoint from the context, the handle, executable memory and any saved return state. The caller keeps the inputs and the exclusive output ownership stable through return.

### Function does

- Reads the low 32 bits of the handle as an unsigned slot index. For an index at or above capacity, writes zero.
- For an index below capacity, writes `entries + index * stride`. Every target reserves `entries = 264 + 16 * (24 + capacity)` bytes before the slots. Linux and macOS poll records consume 8 bytes each within that reservation. Windows records consume 16 bytes each. The slot stride is `32 + 8 * floor((buffer + 7) / 8)`, and a complete selected slot lies within the initialized context extent.
- Returns `OK` (0) for both outcomes. The caller supplies an initialized layout for capacity 1 through 65,536 and buffer 4,096 through 1,073,741,824 bytes. The helper reads the capacity and, for a present index, the stored stride and entries metadata.
- Leaves the context, handle and resources unchanged. The generation bits, selected slot contents, socket descriptors and prior output contents have no effect on execution or output. The callers reconstruct the native address for a present slot and retain responsibility for generation checks, socket state and resource ownership.

### Limits

- Stack of its own: 8 bytes on x86-64 including the return address, 0 bytes on ARM64 and RISC-V.
- The access and branch trace depends on public addresses and whether the public index is below capacity. The helper performs no OS calls.

### ABI

- Role: L0. The symbol is local to its object. The test object adds a probe alias for the linked vectors.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `context`, `handle`, `offset`.

## Function `libp2p_shell_event`

Reserves a zero-initialized event in a byte list.

### Signature

```
libp2p_shell_event(events, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `events` | state | [ByteList](node.md#type-bytelist) of [Event](node.md#type-event) values |
| `request` | input | Two little-endian u64 words containing the record size in bytes and the event kind |

### Returns

- `OK` when the requested record fits, including an exact fit.
- `BUFFER_TOO_SMALL` when the remaining room is smaller than the requested size. The entire list stays unchanged.

### Caller must

- Supply an eight-byte-aligned, exclusively owned list whose accessible extent matches its size header. The data offset is at least 24. Both offset and used byte count are multiples of eight, and their sum is at most the extent.
- Supply a separate, readable, eight-byte-aligned 16-byte request. Its size word is a multiple of eight and at least 16. The caller chooses the kind and size for the event it will complete before publication.
- Keep both regions live throughout the call, separate from the executable image, return path and stack. Concurrent operations may write only separately owned memory.

### Function does

- Computes remaining room from the offset and used byte count. Checks capacity before writing.
- On success increases the used byte count by the record size, writes the size and kind at the old end and zeroes every remaining word of the new record.

### Function never

- Changes any existing event, the request, the offset or the unused bytes beyond the new end.
- Reads old record contents, publishes an incomplete record, calls another function or retains a pointer.

### Effects

- The caller retains ownership and completes the event fields. The helper performs no OS operation and acquires no resources.

### Limits

- The x86-64 return address needs eight stack bytes. ARM64 and RISC-V use no stack space.
- For a request of `16 + 8 × n` bytes, execution takes at most `19 + 5 × n` modeled instructions on ARM64 and x86-64 and `17 + 5 × n` on RISC-V.

### ABI

- Role: L0.
- The local symbol `libp2p_shell_event` uses the section 6 core ABI. The pointers are passed in the order `events`, `request`.

### Reference

- The [Lean reference](../../lean/Reference/ShellEvent.lean) implements the [pinned reservation requirements](https://github.com/bitminetech/asm-libp2p/blob/78dd824758c03814aaf23c3ec19a83290b867b21/docs/reference/shell.md#function-libp2p_shell_event) with a status return and a two-word input. The [capacity proof](../../lean/Proofs/ShellEventReference.lean) bounds every write by the list extent.

### Proofs

- [Libp2p.ShellEvent.X86_64.equal](../../lean/Requirements/ShellEventX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ShellEvent.ARM64.equal](../../lean/Requirements/ShellEventARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ShellEvent.RISCV64.equal](../../lean/Requirements/ShellEventRISCV64Equal.lean) covers Linux.
- The caller establishes the listed memory and ABI conditions. The loader supplies the checked image and a stable return path. The RISC-V user-mode mapping grants ordinary RAM accesses and fetches up to two bytes beyond the last instruction.
- Addresses, list dimensions and requested size are public. The trace is independent of the kind and prior payload. The scalar timing model assumes fixed latency for data operations at the same addresses.

### Test vectors

- The [Lean vectors](../../verification/shell-event/ReferenceVectors.lean) and [shell probes](../../tests/shell/loop.c) cover 4,290 combinations of size, offset, count, kind and remaining capacity. They include zero room, exact fits, one-byte shortages and the largest aligned u64 request.

## Function `libp2p_shell_room`

Gives the bytes left in an event list.

### Signature

```
libp2p_shell_room(events, room) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `events` | input | Three little-endian u64 header words of a [ByteList](node.md#type-bytelist) |
| `room` | output | One little-endian u64 |

### Caller must

- Supply an eight-byte-aligned input with at least 24 readable bytes independently of its header values, and an eight-byte-aligned output with eight writable bytes. Both extents must fit without address wrap. The caller owns the output exclusively and keeps it separate from the input, executable code and any stack or return storage.
- Keep the input header and return storage stable for the call. A peer may access independently permitted, disjoint bytes. A caller that uses the result to advance in an event list establishes the entire allocation extent, list layout and event invariants before that later use.
- Treat the code, argument addresses and return target as public. Permit disclosure of the exact saturated room value through the caller-owned output. Keep other header information and event payloads under the caller's disclosure policy, including when choosing to invoke the query or using its result.

### Function does

- Read `size`, `offset` and `count` at offsets 0, 8 and 16. Write the nonnegative result of subtracting `offset` and then `count` from `size`. Each subtraction saturates at zero. An offset past size, a count past the remaining extent and an offset-plus-count overflow all produce zero. All three header words may contain arbitrary bits.
- Return status zero for every call that meets the extent, permissions and ownership requirements. The room value describes header arithmetic. Its computation only requires the fixed header.

### Function never

- Read event payloads, access an address derived from header values, or write to the input or any bytes outside the output.
- Invoke another function or an OS operation, retain either buffer, enqueue an action or change resource ownership.

### Limits

At most thirteen modeled instructions. The leaf uses zero private stack bytes. On x86-64, return consumes the existing eight-byte return slot.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `events`, `room`.

### Reference

[Saturating room calculation](../../lean/Reference/ShellRoom.lean) and [model assumptions](../models/shell-room.md).

## Function `libp2p_shell_conn_event`

Appends one connection event to a byte list.

### Signature

```
libp2p_shell_conn_event(events, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `events` | state | [ByteList](node.md#type-bytelist) of [Event](node.md#type-event) values |
| `request` | input | Three little-endian u64 words containing kind, [connection handle](node.md#type-handle) and value |

### Returns

- `OK` when at least 32 bytes remain.
- `BUFFER_TOO_SMALL` otherwise. All bytes of the list stay unchanged.

### Caller must

- Provide an exclusively owned, eight-byte-aligned list with its actual accessible extent in the size header. Its data offset is at least 24. The offset and used count are multiples of eight and their sum fits in the extent.
- Supply a separate, readable, eight-byte-aligned 24-byte request. The caller selects CONNECTED, DIAL_FAILED, SENT or CLOSED and supplies the appropriate handle and value. The value is zero, an error or a byte count.
- Keep the regions live and separate from code and the return path. Reserve space before an irreversible operation that requires delivery. Other workers may write only independently owned memory.

### Function does

- Checks capacity before the first store. On success, increases the count by 32 and writes the size, kind, handle and value at the old end of the list.

### Function never

- Changes any earlier record, the request or the remaining unused bytes. Reads no payload from the list and retains no pointer.

### Effects

- The caller owns the resulting list and is responsible for delivery. The helper performs no OS operations and acquires no resources.

### Limits

- Uses eight stack bytes on x86-64 for the return address and zero on ARM64 and RISC-V.
- Executes at most 20 instructions on x86-64 and ARM64 and 19 on RISC-V.

### ABI

- Role: L0.
- The local symbol `libp2p_shell_conn_event` uses the section 6 core ABI. The pointers are passed in the order `events`, `request`.

### Reference

- The [Lean reference](../../lean/Reference/ShellConnEvent.lean) follows the [pinned connection event requirements](https://github.com/bitminetech/asm-libp2p/blob/79d75d0b0dcd7d28fc3f3cd37ad99261679473ff/docs/reference/shell.md#function-libp2p_shell_conn_event) with a status return and one input record. The [bounds proof](../../lean/Proofs/ShellConnEventReference.lean) covers all five destinations.

### Proofs

- [Libp2p.ShellConnEvent.X86_64.equal](../../lean/Requirements/ShellConnEventX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ShellConnEvent.ARM64.equal](../../lean/Requirements/ShellConnEventARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ShellConnEvent.RISCV64.equal](../../lean/Requirements/ShellConnEventRISCV64Equal.lean) covers Linux.
- The caller establishes the memory and ABI conditions. The loader supplies the checked image and return target. RISC-V requires ordinary user-mode RAM and fetch access to two bytes past the last instruction.
- The trace depends on public addresses and list dimensions. It is independent of the request contents and prior payload under the scalar fixed-latency timing model.

### Test vectors

- The [Lean vectors](../../verification/shell-conn-event/ReferenceVectors.lean) and [shell probes](../../tests/shell/loop.c) check 1,320 combinations of four event kinds, six offsets, five counts and eleven remaining capacities, with full-width handle and value fields.

## Function `libp2p_shell_drop`

Ends one connection and appends CLOSED to the event list.

### Signature

```
libp2p_shell_drop(entry, events, error) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | resource context | The 32-byte header of a [ShellEntry](#type-shellentry) |
| `events` | state | [ByteList](node.md#type-bytelist) of [Event](node.md#type-event) values |
| `error` | input | u64 OS error or zero on an orderly disconnect |

### Returns

Returns 0 after publishing the record and releasing the socket. Returns 1 when fewer than 32 bytes remain. The caller can retry with more room.

### Caller must

- Supply a live, exclusively owned socket without outstanding operations, concurrent users or blocking linger. The native close must complete and consume the descriptor. Use a valid descriptor in the native range and initialize Winsock on Windows.
- Borrow separate, nonwrapping, eight-byte-aligned buffers and protect them from concurrent mutation. Keep them separate from code, return storage and the stack frame.
- Supply a list with a 24-byte header. The offset and used count are multiples of eight. The offset is at least 24 and offset plus count fits within the accessible extent.
- Reserve space before performing other irreversible work whose outcome requires this event.

### Function does

- Checks capacity before changing any memory outside its private stack frame.
- Appends the four words 32, 6, connection handle and error. Increases the used count by 32.
- Sets the socket to NONE and clears state and pending length. Calls native close exactly once on the original socket.

### Function never

- Changes caller memory or closes the socket on failure.
- Changes the connection handle, send-buffer contents, input error, earlier events or bytes past the appended record.
- Retains a pointer or retries a close.

### Effects

The caller owns the event list. On success the context no longer owns the socket. The error word describes the disconnect. A diagnostic from the native close does not replace it.

### Limits

At most 32 modeled steps including one native boundary. Linux allocates no private frame. macOS and Windows use 16 bytes on ARM64 and 48 bytes on x86-64 including the native return link. The incoming x86-64 return slot takes eight more bytes. Native internals and waiting time are outside these bounds.

### ABI

- Role: L0.
- The local symbol `libp2p_shell_drop` uses the core ABI with three pointers in signature order. The native calls follow their platform ABI.

### Reference

The [reference](../../lean/Reference/ShellDrop.lean) uses the [pinned release contract](https://github.com/bitminetech/asm-libp2p/blob/bfac85b05eb6414ef202ad724197a104aab57e34/docs/reference/shell.md#function-libp2p_shell_drop) and the [connection event layout](../../lean/Reference/ShellConnEvent.lean). The [model](../models/shell-drop.md) records OS assumptions and trace boundaries.

### Proofs

- [Libp2p.ShellDrop.X86_64.Linux.equal](../../lean/Requirements/ShellDropX86_64LinuxEqual.lean) covers Linux on X86_64.
- [Libp2p.ShellDrop.X86_64.MacOS.equal](../../lean/Requirements/ShellDropX86_64MacOSEqual.lean) covers macOS on X86_64.
- [Libp2p.ShellDrop.X86_64.Windows.equal](../../lean/Requirements/ShellDropX86_64WindowsEqual.lean) covers Windows on X86_64.
- [Libp2p.ShellDrop.ARM64.Linux.equal](../../lean/Requirements/ShellDropARM64LinuxEqual.lean) covers Linux on ARM64.
- [Libp2p.ShellDrop.ARM64.MacOS.equal](../../lean/Requirements/ShellDropARM64MacOSEqual.lean) covers macOS on ARM64.
- [Libp2p.ShellDrop.ARM64.Windows.equal](../../lean/Requirements/ShellDropARM64WindowsEqual.lean) covers Windows on ARM64.
- [Libp2p.ShellDrop.RISCV64.equal](../../lean/Requirements/ShellDropRISCV64Equal.lean) covers Linux on RISCV64.

### Test vectors

The [Lean cases](../../verification/shell-drop/ReferenceVectors.lean) and [native probes](../../tests/shell/loop.c) use 256 layouts and values, each with one short and one sufficient capacity. They check all event words, the entire header, unchanged surrounding bytes and both status codes. The probes check socket liveness before and after release.

## Function `libp2p_shell_flush`

Writes what the send buffer of a connection holds.

### Signature

```
libp2p_shell_flush(entry, events)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entry` | state | [`ShellEntry`](#type-shellentry) |
| `events` | state | [`ByteList`](node.md#type-bytelist) of [`Event`](node.md#type-event) values |

### Before calling

- Supply an exclusively owned connection with a nonblocking socket and at most 1 GiB queued. Keep the entry and the event list eight-byte aligned, writable and separate from each other, code and stack. Follow the [send service conditions](../models/shell-flush.md).

### Returns

- Status 1 if the queue is nonempty and fewer than 64 bytes remain in the event list. No socket operation or output change occurs in this case.
- Status 0 otherwise. Read the events to detect a socket failure.

### Function does

- Stops on an empty queue, a zero-byte write or a would-block indication. Compacts the unsent suffix after partial progress. Reports the total positive byte count in one SENT event.
- On any other send error, reports progress first, then uses `libp2p_shell_drop` to retire the socket and append CLOSED with the error number.

### Limits

- Reserve 144 bytes on ARM64, 160 on RISC-V and 152 below the incoming return address on x86-64. Include eight more bytes for an outgoing x86-64 call. For nested calls on macOS and Windows allow another 16 bytes on ARM64 or 48 on x86-64. Native services require additional headroom.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_flush`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `entry`, `events`.

## Function `libp2p_shell_move`

Moves the unsent suffix to the start of a socket send buffer.

### Signature

```
libp2p_shell_move(job, empty, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `job` | input | Six little-endian u64 words holding 1, 0, used bytes, sent bytes, 0 and remaining bytes |
| `empty` | input | Zero-byte source, which may use the job address |
| `state` | state | Send buffer of at least the declared used length |

### Returns

- Status zero for a well-formed compaction job.

### Caller must

- Supply the sent prefix length at most equal to the occupied length and set the count to their difference.
- Establish each accessible extent independently. Align all three pointers to eight bytes. Separate state from the arguments, stack and code.
- Hold exclusive access to the send buffer and keep the job stable until return. Concurrent writes may touch only independent storage.
- Treat addresses, lengths and descriptor words as public. Protect the payload, temporary registers and post-call buffer contents. Control invocation timing and publication of the result.

### Function does

- Copies the remaining bytes from the pre-call buffer to the front in order. The ranges may overlap.
- Preserves every byte outside the destination range, including the unused tail.

### Function never

- Accesses a socket, makes an OS call, or retains any buffer.

### Limits

- Uses eight stack bytes on x86-64 for the return address and zero on ARM64 and RISC-V.
- For a count of n bytes, executes at most 38 + 8n modeled instructions on x86-64, 34 + 6n on ARM64 and 31 + 7n on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_move`, local to the shell object.
- Convention: section 6 core ABI.
- Argument order: `job`, `empty`, `state`.

### Reference

- The [Lean reference](../../lean/Reference/ShellMove.lean) implements the [pinned flush requirement](https://github.com/bitminetech/asm-libp2p/blob/5203fe11a584b842084b6e927522770229a19427/docs/reference/shell.md#function-libp2p_shell_flush).
- The [descriptor proof](../../lean/Proofs/ShellMoveReference.lean) relates the pre-call suffix to the shared [copy reference](../../lean/Reference/Copy.lean).

### Proofs

- Each `equal` theorem covers the local instance of the copy instructions and establishes exact compaction, status, frame, termination, scheduling and public trace.
- [Libp2p.ShellMove.X86_64.equal](../../lean/Requirements/ShellMoveX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ShellMove.ARM64.equal](../../lean/Requirements/ShellMoveARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ShellMove.RISCV64.equal](../../lean/Requirements/ShellMoveRISCV64Equal.lean) covers Linux.

### Test vectors

- [Lean vectors](../../verification/shell-move/ReferenceVectors.lean) and [shell probes](../../tests/shell/loop.c) check all 2,145 pairs of occupied and sent byte counts through 64, including empty ranges and overlap.

## Function `libp2p_shell_move_any`

Appends the bytes of a SEND action to a separate socket send buffer.

### Signature

```
libp2p_shell_move_any(job, source, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `job` | input | Six little-endian u64 words holding 0, count, capacity, 0, occupied length and count |
| `source` | input | The count bytes of the SEND payload |
| `state` | state | Send buffer of the declared capacity |

### Returns

- Status zero for a well-formed append job.

### Caller must

- Establish each accessible extent independently and ensure the sum of the occupied length and count fits in the capacity.
- Supply eight-byte-aligned buffers. Keep the source separate from state even when the count is zero. Separate state from the job, stack and code.
- Keep the source and job stable. Protect state from concurrent access and restrict other writes to independent storage.
- Treat addresses, counts and descriptor fields as public. Protect payloads, temporary registers and the resulting buffer. Control invocation timing and any publication of data.

### Function does

- Writes the count source bytes in order starting at the occupied length.
- Preserves the prefix, remaining room, source and job. The caller updates the recorded buffer length after return.

### Function never

- Retains a buffer, sends bytes on the socket or takes ownership of the action.

### Limits

- Uses eight stack bytes on x86-64 for the return address and zero on ARM64 and RISC-V.
- For a count of n bytes, executes at most 38 + 8n modeled instructions on x86-64, 34 + 6n on ARM64 and 31 + 7n on RISC-V.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_move_any`, local to the shell object.
- Convention: section 6 core ABI.
- Argument order: `job`, `source`, `state`.

### Reference

- The [Lean reference](../../lean/Reference/ShellMoveAny.lean) implements the [pinned shell copy requirement](https://github.com/bitminetech/asm-libp2p/blob/0dc8d24051a241ad2762ac60dcbd0119a397c87c/docs/reference/shell.md#function-libp2p_shell_move_any).
- The [descriptor proof](../../lean/Proofs/ShellMoveAnyReference.lean) relates the disjoint append to the shared [copy reference](../../lean/Reference/Copy.lean).

### Proofs

- Each `equal` theorem covers the local copy instructions and establishes the exact append, zero status, frame, termination, scheduling and public trace.
- [Libp2p.ShellMoveAny.X86_64.equal](../../lean/Requirements/ShellMoveAnyX86_64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ShellMoveAny.ARM64.equal](../../lean/Requirements/ShellMoveAnyARM64Equal.lean) covers Linux, macOS and Windows.
- [Libp2p.ShellMoveAny.RISCV64.equal](../../lean/Requirements/ShellMoveAnyRISCV64Equal.lean) covers Linux.

### Test vectors

- [Lean vectors](../../verification/shell-move-any/ReferenceVectors.lean) and [assembly probes](../../tests/shell/loop.c) check all 2,145 valid pairs of occupied length and payload length in a 64-byte buffer, including unaligned append offsets and exact fits.

## Function `libp2p_shell_accept`

Accepts one connection of a listening socket.

### Signature

```
libp2p_shell_accept(context, events, listener)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | resource context | [`ShellContext`](#type-shellcontext) |
| `events` | state | [`ByteList`](node.md#type-bytelist) of [`Event`](node.md#type-event) values |
| `listener` | input | pointer to the aligned native socket word in the listener table |

### Before calling

- Use a live nonblocking listener in one of the four listener slots. Give the caller exclusive access to the context, pending table and event list. Follow the [socket and buffer conditions](../models/shell-accept.md).

### Returns

- Return status 0. A new ACCEPTED record signals a successful reservation.

### Function does

- Check for 56 free event bytes and select the first free pending slot. If either check fails, leave the backlog alone.
- Try to accept one socket. On failure leave the table and event count unchanged. On success request TCP_NODELAY, retain the socket in the selected slot and append ACCEPTED using the socket as the token. Use four zero address words if peer conversion fails.

### Limits

- Search at most 16 slots. The function uses 304 bytes on x86-64 including the incoming return address, 256 bytes on macOS ARM64 and 208 bytes on Linux ARM64, Windows ARM64 and Linux RISC-V. Nested calls require additional stack space.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_accept`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`, `events`, `listener`.

## Function `libp2p_shell_poll_set`

Prepares one native record for a later poll.

### Signature

```
status = libp2p_shell_poll_set(&socket, &events, &index, array)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `socket` | input | Eight-byte little-endian word holding native socket bits |
| `events` | input | Eight-byte little-endian word holding event bits |
| `index` | input | Eight-byte little-endian unsigned record index |
| `array` | native resource context | Borrowed native record array, in-place update |

### Returns

Status zero for every valid call. There is no separate output buffer.

### Caller must

- Supply valid eight-byte-aligned argument buffers and an eight-byte-aligned array with an independently established accessible extent of `count` complete records. Supply an index smaller than `count`. The byte range of the array must not wrap the address space.
- Keep all three input buffers stable and disjoint from the selected record. Grant the leaf exclusive ownership of the selected record for the call, including Windows padding. Keep executable code and the ABI return storage protected and separate from the selected record. Any other peer access is permitted only within independently authorized, disjoint memory. Finish or exclude any pending native poll access to the borrowed record before calling.
- Treat the layout, index and memory addresses as public. Permit disclosure of the socket's native-width low bits and the low 16 event bits within the caller-owned record. Keep the Windows padding private to the native array and exclude it from serialization, logging and comparisons of record values. Establish invocation timing and subsequent use under the caller's disclosure policy.

### Function does

- Write the low 32 socket bits at offset zero of the eight-byte POSIX record, or all 64 socket bits at offset zero of the sixteen-byte Windows record.
- Write the low 16 event bits at offset four on POSIX or eight on Windows. Write zero to the following two-byte `revents` field.

### Function never

- Read the previous record contents or modify any bytes outside the three native fields. On Windows, bytes 12–15 are unobserved ABI padding and retain their exact prior bytes.
- Invoke an OS operation or another function, retain a buffer, publish an action, close a socket or transfer ownership.

### Limits

At most ten modeled instructions. The leaf allocates no stack bytes. The x86-64 return consumes the existing eight-byte ABI return slot.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_poll_set`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `&socket`, `&events`, `&index`, `array`.

### Reference

[Native record reference](../../lean/Reference/ShellPollSet.lean) and [OS layout assumptions](../models/shell-poll-set.md).

## Function `libp2p_shell_poll_events`

Reads the returned events of one native poll entry.

### Signature

```
libp2p_shell_poll_events(index, array, output) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `index` | input | One little-endian u64, aligned to eight bytes |
| `array` | input | Native poll records at an eight-byte-aligned address |
| `output` | output | One little-endian u64, aligned to eight bytes |

### Caller must

- Establish the array's accessible extent independently of the index and record contents. For `count` records, at least `count * stride` bytes must be accessible with a nonwrapping address range and `index < count`.
- Protect the index and selected `revents` bytes until return. A completed OS poll or the caller initializes the selected field. Other bytes of the array may contain arbitrary values.
- Give the call exclusive access to the output word, separate from the whole array, index, code and any x86-64 return word. Input ranges may overlap if both views meet their conditions.
- Allow peer writes only to independently owned bytes outside the index, selected halfword, output, reachable code and return storage. No outstanding OS operation may write the selected field. Hold array lifetime and access permissions stable until return.
- Treat the index, argument addresses and return address as public. Any further interpretation or publication of the result belongs to the caller.

### Function does

- Reads the two bytes at `array + index * stride + reventsOffset` and interprets them as an unsigned little-endian 16-bit value. Writes that value zero-extended to the output word and returns status 0.

| System | Native record | Stride in bytes | `reventsOffset` in bytes |
|---|---|---:|---:|
| Linux | `pollfd` | 8 | 6 |
| macOS | `pollfd` | 8 | 6 |
| Windows | `WSAPOLLFD` | 16 | 10 |

### Function never

- Reads other fields, native padding, or previous output bytes.
- Changes the poll array, index, descriptor ownership, or permissions. It makes no calls and retains no arguments or pending accesses.

### Limits

- Fixed execution path. ARM64 retires 6 instructions. Linux and macOS x86-64 retire 5, Windows x86-64 retires 6, and Linux RV64 retires 7.
- x86-64 reads the eight-byte ABI return address. The function allocates no stack on any target.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_poll_events`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `index`, `array`, `output`.

### Reference

- [Native layouts and model assumptions](../models/shell-poll-events.md).
- [Lean reference](../../lean/Reference/ShellPollEvents.lean).

## Function `libp2p_shell_fcntl`

Sets nonblocking mode or close-on-exec on Darwin.

### Signature

    libp2p_shell_fcntl(socket, command, value, result) -> status

### Arguments

| Name | Role | Type |
|---|---|---|
| socket | input | pointer to u64 |
| command | input | pointer to u64 |
| value | input | pointer to u64 |
| result | output | pointer to u64 |

### Function does

- The socket owner supplies F_SETFL with O_NONBLOCK or F_SETFD with FD_CLOEXEC.
- The wrapper places the variadic word on the stack on ARM64 and in rdx with al zero on x86-64.
- The wrapper returns status zero and stores the native 32-bit return value zero-extended in the result word. On failure the result is 0xffffffff and errno is available to the caller.

### Limits

- The caller holds the descriptor stable and supplies eight-byte aligned words. The result is disjoint from the inputs and all four words are disjoint from the private frame.
- Stack use is 24 bytes on x86-64 including both return addresses, and 32 bytes on ARM64. The native service uses additional stack space.

### ABI

- Role: L0.
- OS: macOS.
- Symbol: `libp2p_shell_fcntl`, local to its object.
- Section 6 buffer arguments in signature order. The native service uses the Darwin calling convention.

### Effects

- The flags and error follow the [descriptor reference](../../lean/Reference/ShellFcntl.lean). All inputs and results are public. The owner holds the descriptor and its open file description exclusively.
- The [Darwin service](../models/shell-fcntl.md) is synchronous. It retains no storage and submits no work. A failed setter leaves both flags unchanged.
- At most 16 modeled steps on ARM64 and 14 on x86-64, including the named import operation.

## Function `libp2p_shell_prepare`

Makes a newly opened Darwin socket nonblocking and close-on-exec and suppresses SIGPIPE.

### Signature

```
libp2p_shell_prepare(request, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `request` | input | five u64 words |
| `result` | output | one u64 word |

### Caller must

- Supply a descriptor followed by the two command and value pairs F_SETFL, O_NONBLOCK, F_SETFD, FD_CLOEXEC. Their Darwin encodings are 4, 4, 2, 1.
- Pass eight-byte aligned, disjoint buffers. Provide read access to both buffers and write access to the result.
- Hold the socket and its open file description exclusively throughout the operation. A caller that receives an error for a newly acquired socket reads errno and closes that socket.

### Function does

- Calls [descriptor control](#function-libp2p_shell_fcntl) for each pair in order and then sets SO_NOSIGPIPE using the last input word as a native integer one.
- Stops on the first failure. Earlier successful settings persist until the owner closes the socket. The function neither closes the socket nor retains a pointer.
- Returns status zero with the zero-extended native result in the output. Zero means success. The value 0xffffffff means failure with errno available to the owner. Initial output bytes have no effect.

### Limits

- At most 61 modeled instructions on x86-64 and 63 on ARM64, including the called code and three named operations.
- Private stack including the nested wrapper and return slots uses 56 bytes on x86-64 and 64 on ARM64. Native services require additional stack space.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_prepare`, local to its object.
- OS: macOS.
- The core calling convention applies to both buffer arguments in signature order. The native services follow Darwin conventions.

### Reference

The [interaction reference](../../lean/Reference/ShellPrepare.lean) tracks each request and flag change. The [Darwin model](../models/shell-prepare.md) details the native boundary and assumptions.

## Function `libp2p_shell_socket`

Opens a non-blocking TCP socket.

### Signature

```
libp2p_shell_socket(context) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | exclusive resource context | 8-byte aligned array of little-endian u64 words |

### Function does

- Read the public native address family in word zero and attempt to acquire one fresh TCP socket. The caller has already committed to consuming the outcome.
- On macOS the caller supplies six words. Words one through four contain 4, 4, 2, 1 for the checked `libp2p_shell_prepare` setters. Word five is a private result slot for preparation.
- On Windows the caller supplies one word and an active Winsock session. Apply `libp2p_shell_nonblock` to a successful acquisition.
- On setup failure capture the thread error, release the acquired socket once and preserve the original error. Acquisition failure skips setup and close.

### Outputs

- Return status zero for all declared outcomes. Replace word zero with the acquired handle or the 64-bit negation of the zero-extended native error. Success transfers one exclusive socket to the caller. Failure transfers none.

### Limits

- The caller provides the complete context, disjoint from the private stack, executable code, return storage and thread error cell. Calls are serialized through return.
- Local frame size is 32 bytes on ARM64 and 8 bytes on Darwin x86-64 or 40 bytes on Windows x86-64. Including nested library frames, reserve 96 bytes on Darwin ARM64, 64 bytes on Windows ARM64, 64 bytes on Darwin x86-64 or 96 bytes on Windows x86-64 below the entry stack pointer. Reserve the x86-64 return slot and native stack separately.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_socket`, local to its object.
- OS: macOS, Windows.
- Convention: the core ABI passes one context pointer in x0 or rdi. Calls to named OS boundaries use the native ABI. No supplied pointer survives the invocation.
- Argument order: `context`.

## Function does

- Opens the socket, then macOS: `libp2p_shell_prepare`; Windows: `libp2p_shell_nonblock`.
- Closes it again when that fails.

### Limits

- Stack of its own: 304 bytes on macOS x86-64, 144 bytes on macOS ARM64, 112 bytes on Windows x86-64, 112 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_socket`, local to its object.
- OS: macOS, Windows.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention. It returns the socket, or minus the error number, not a status.
- Argument order: `family`.

## Function `libp2p_shell_accept_one`

Accepts one connection and prepares its socket for non-blocking I/O.

### Signature

```
libp2p_shell_accept_one(context, address, length) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | exclusive resource context | one native listener word on Windows or six words on macOS |
| `address` | native address storage | 128 writable bytes |
| `length` | state | u64 initially 128, with a native four-byte length in the low half |

### Function does

- Reserve a free accepting slot and event space in the caller before invoking this operation. The original listener stays open and remains owned by the caller.
- Pass the listener and exact address and length pointers to accept. On macOS the caller supplies 4, 4, 2, 1 in context words one through four and a temporary word at index five for `libp2p_shell_prepare`. On Windows the caller provides an active Winsock session and the accepted socket goes through `libp2p_shell_nonblock`.
- If accept fails, read the thread error without touching another socket. If preparation fails, capture the error before closing the newly accepted socket exactly once.

### Outputs

- Return status zero after processing the native outcome. Replace context word zero with the prepared handle or the negative of the zero-extended native error. A prepared handle transfers to the caller together with the peer address and length. On failure the peer storage is scratch and must be ignored.

### Limits

- Supply three disjoint eight-byte aligned buffers and serialize access to the listener, thread error and accepting context. All other context words except the macOS temporary retain their input values.
- The wrapper allocates 32 bytes on ARM64, 8 on Darwin x86-64 and 40 on Windows x86-64. Including nested library frames reserve 96 bytes on Darwin ARM64, 64 on Windows ARM64, 64 on Darwin x86-64 and 96 on Windows x86-64 below the entry stack pointer. Account separately for the x86-64 return slot and native stack.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_accept_one`, local to its object.
- OS: macOS, Windows.
- Convention: the core ABI for each ISA and the platform convention for named OS APIs.
- Argument order: `context`, `address`, `length`.

## Function `libp2p_shell_wsa_start`

Starts Winsock 2.2 for a context.

### Signature

```
libp2p_shell_wsa_start(context) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | state | [`ShellContext`](#type-shellcontext) |

### Returns

- Status zero acquires one Winsock reference. Status 8 reports a failed startup.

### Caller must

- Pass a fresh eight-byte aligned context with its started word at offset 72 set to zero.
- Grant exclusive access to the context and a private stack, including native call headroom.
- Use the Windows Winsock 2.2 profile outside loader callbacks. Reserve one cleanup obligation for a successful startup.

### Function does

- Calls WSAStartup and records that it started.
- Gives `LIBP2P_OK`, or `LIBP2P_OS_ERROR` when WSAStartup fails.

### Function never

- Changes context bytes other than the started word.
- Retains the address of the temporary WSADATA buffer.
- Acquires a Winsock reference or changes the context on failure.

### Effects

- Calls WS2_32!WSAStartup once with version 2.2 and a private 408-byte WSADATA buffer.
- Sets the started word to one on success. All native error codes map to status 8.
- Treats the buffer addresses, request and native success decision as public.

### Limits

- At most 12 modeled steps on x86-64 and 19 on ARM64, including the named native API operation.


- Stack of its own: 472 bytes on Windows x86-64, 448 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_wsa_start`, local to its object.
- OS: Windows.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention. It returns a status.
- Argument order: `context`.

### Reference

- The [startup reference](../../lean/Reference/ShellWsaStart.lean) defines the request, status and reference count. The [Windows boundary](../models/shell-wsa-start.md) records the native assumptions.

### Proofs

- [`Libp2p.ShellWsaStart.ARM64.equal`](../../lean/Requirements/ShellWsaStartARM64Equal.lean) covers all nine claims on Windows ARM64.
- [`Libp2p.ShellWsaStart.X86_64.equal`](../../lean/Requirements/ShellWsaStartX86_64Equal.lean) covers all nine claims on Windows x86-64.

### Test vectors

- The [Lean cases](../../verification/shell-wsa-start/ReferenceVectors.lean) cover successful acquisition and nonzero results. The [Windows loop probe](../../tests/shell/loop.c) checks the context and balances every successful call with cleanup.

## Function `libp2p_shell_wsa_end`

Stops Winsock when the context started it.

### Signature

```
libp2p_shell_wsa_end(context)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | state | [`ShellContext`](#type-shellcontext) |

### Returns

- Status zero when inactive or after successful cleanup. Status 8 on native failure.

### Caller must

- Pass a valid eight-byte aligned context. Its started word at offset 72 is zero or one. One represents an outstanding Winsock reference owned by this context.
- Hold exclusive access to the context. Serialize process reference changes, drain outstanding operations before final cleanup and provide native stack headroom.

### Function does

- Calls WSACleanup once, when the context records a start.

### Function never

- Calls Winsock for an inactive context.
- Changes any context byte outside the started word.

### Effects

- Successful cleanup releases one reference and clears the started word. Failure leaves the word set for retry. The close caller reports completion of socket teardown independently of this cleanup result.
- The context and stack addresses, started flag and native success decision are public.

### Limits

- At most 12 modeled steps on x86-64 and 16 on ARM64, including the named native API operation.


- Stack of its own: 56 bytes on Windows x86-64, 32 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_wsa_end`, local to its object.
- OS: Windows.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`.

### Reference

- The [cleanup reference](../../lean/Reference/ShellWsaEnd.lean) defines the request, status and reference count. The [Windows boundary](../models/shell-wsa-end.md) records the native assumptions.

### Proofs

- [`Libp2p.ShellWsaEnd.ARM64.equal`](../../lean/Requirements/ShellWsaEndARM64Equal.lean) covers all nine claims on Windows ARM64.
- [`Libp2p.ShellWsaEnd.X86_64.equal`](../../lean/Requirements/ShellWsaEndX86_64Equal.lean) covers all nine claims on Windows x86-64.

### Test vectors

- The [Lean cases](../../verification/shell-wsa-end/ReferenceVectors.lean) check reference counts, inactivity and error outcomes. The [Windows loop probe](../../tests/shell/loop.c) checks repeated cleanup and guard words.

## Function `libp2p_shell_nonblock`

Makes a socket non-blocking.

### Signature

```
libp2p_shell_nonblock(socket)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `socket` | input | u64 SOCKET handle |

### Returns

- Status zero on success. Status 8 on failure, with the native thread error available to the caller.

### Caller must

- Pass an eight-byte aligned input buffer containing a socket handle. Provide private stack space, including native call headroom.
- Hold a Winsock reference. Own any live socket exclusively for the duration of this request. An invalid handle can yield a native error.

### Function does

- Calls ioctlsocket with FIONBIO 1.

### Function never

- Changes the input buffer, closes the socket or submits asynchronous work.

### Effects

- On success the socket becomes nonblocking. On failure the mode remains unchanged. The creating or accepting caller reads the last error before closing the failed socket.
- The addresses, handle and native success decision are public.

### Limits

- At most 13 modeled steps on x86-64 and 16 on ARM64, including the named native operation.


- Stack of its own: 56 bytes on Windows x86-64, 32 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_nonblock`, local to its object.
- OS: Windows.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `socket`.

### Reference

- The [mode reference](../../lean/Reference/ShellNonblock.lean) defines the request, status and outcome. The [Windows boundary](../models/shell-nonblock.md) records the native assumptions.

### Proofs

- [`Libp2p.ShellNonblock.ARM64.equal`](../../lean/Requirements/ShellNonblockARM64Equal.lean) covers all nine claims on Windows ARM64.
- [`Libp2p.ShellNonblock.X86_64.equal`](../../lean/Requirements/ShellNonblockX86_64Equal.lean) covers all nine claims on Windows x86-64.

### Test vectors

- The [Lean cases](../../verification/shell-nonblock/ReferenceVectors.lean) check full-width handles, prior modes and native results. The [Windows loop probe](../../tests/shell/loop.c) covers TCP, UDP, repeated requests, invalid handles and guard words.

## Function `libp2p_shell_poll`

Waits with WSAPoll, or sleeps when it fails.

### Signature

```
libp2p_shell_poll(array, count, timeout)
Outputs: ready
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `array` | resource context | Native WSAPOLLFD entries |
| `count` | input | u64 |
| `timeout` | input | u64 milliseconds, at most 2^31 - 1 |

### Outputs

| Name | Role | Type |
|---|---|---|
| `ready` | output | u64 number of ready entries |

### Returns

- Status zero, including after the fallback wait.

### Caller must

- Pass eight-byte aligned pointers to count, timeout and ready words and a native array of count readable and writable 16-byte entries. Count and timeout must fit in a nonnegative signed 32-bit integer.
- Keep the input words stable and supply a disjoint output and stack with native call headroom. Hold a Winsock reference, own the array exclusively and keep the socket references stable. Invalid entries can cause a native error.

### Function does

- Polls the entries with the supplied timeout. On success, writes the number of entries with nonzero returned events.
- On a poll error, calls Sleep with the original timeout and writes zero.

### Function never

- Changes the count, timeout, socket handles, requested event bits or descriptor padding.
- Closes a socket, submits asynchronous work or retries a failed poll.

### Effects

- Only the two returned-event bytes at offset 10 in each array entry can change. Ignore these bytes on poll failure. Calls complete synchronously and release all borrowed storage.
- The addresses, descriptors, count, timeout, returned events, ready count and native error decision are public.

### Limits

- At most 20 modeled steps on x86-64 and 18 on ARM64 including native operations. Scheduling and native waiting time are external.
- Stack use is 72 bytes on Windows x86-64 including both return addresses and 32 bytes on Windows ARM64. Native implementations add their own stack.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_poll`, local to its object.
- OS: Windows.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `array`, `count`, `timeout`, `ready`.

### Reference

- The [poll reference](../../lean/Reference/ShellPollWindows.lean) defines the outcome, changed bytes and sleep request. The [Windows boundary](../models/shell-poll.md) records the native assumptions.

### Proofs

- [`Libp2p.ShellPollWindows.ARM64.equal`](../../lean/Requirements/ShellPollWindowsARM64Equal.lean) covers all nine claims on Windows ARM64.
- [`Libp2p.ShellPollWindows.X86_64.equal`](../../lean/Requirements/ShellPollWindowsX86_64Equal.lean) covers all nine claims on Windows x86-64.

### Test vectors

- The [Lean cases](../../verification/shell-poll/ReferenceVectors.lean) check event counts, timeouts and errors. The [loop probe](../../tests/shell/loop.c) checks native polling and guards.

## Function `libp2p_shell_udp_read`

Turns the datagrams waiting on a UDP socket into DATAGRAM events.

### Signature

```
libp2p_shell_udp_read(context, events, index)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | resource context | [`ShellContext`](#type-shellcontext) |
| `events` | output | [`ByteList`](node.md#type-bytelist) of [`Event`](node.md#type-event) values |
| `index` | input | pointer to an aligned u64 holding the UDP socket ID |

### Before calling

- Use an index from 0 through 3 for a live nonblocking UDP socket. Supply separate aligned buffers and exclusive access to the socket and the event list. Follow the [receive service conditions](../models/shell-udp-read.md).

### Returns

- Status 0 on every normal return. The updated event-list count identifies the published data.

### Function does

- While the list has at least 2,112 bytes free, receive up to 2,048 bytes into the next record. Validate and convert the sender with `libp2p_shell_address`. Write the size, kind, socket ID and payload length, then publish by advancing the count.
- Stop on insufficient room, a receive failure, an out-of-range result or an invalid sender. A failed attempt can leave bytes beyond the published end. A zero-length datagram with a valid sender produces a 64-byte event.

### Limits

- Reserve 208 bytes on ARM64 and RISC-V. On x86-64 reserve 296 bytes below the incoming return address, plus eight bytes for an outgoing return address. Allow additional space for native services.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_udp_read`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `context`, `events`, `index`.

## Function `libp2p_shell_udp_socket`

Opens a non-blocking UDP socket.

### Signature

```
libp2p_shell_udp_socket(context) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | exclusive resource context | 8-byte aligned array of little-endian u64 words |

### Function does

- Read the public native address family in word zero and attempt to acquire one fresh UDP socket. The caller has already committed to consuming the outcome.
- On macOS the caller supplies six words. Words one through four contain 4, 4, 2, 1 for the checked `libp2p_shell_prepare` setters. Word five is a private result slot for preparation.
- On Windows the caller supplies one word and an active Winsock session. Apply `libp2p_shell_nonblock` to a successful acquisition. After successful setup, attempt reset suppression with `libp2p_shell_no_connreset`. A suppression error leaves the socket usable with the previous reporting policy.
- On setup failure capture the thread error, release the acquired socket once and preserve the original error. Acquisition failure skips setup and close.

### Outputs

- Return status zero for all declared outcomes. Replace word zero with the acquired handle or the 64-bit negation of the zero-extended native error. Success transfers one exclusive socket to the caller. Failure transfers none.

### Limits

- The caller provides the complete context, disjoint from the private stack, executable code, return storage and thread error cell. Calls are serialized through return.
- Local frame size is 32 bytes on ARM64 and 8 bytes on Darwin x86-64 or 40 bytes on Windows x86-64. Including nested library frames, reserve 96 bytes on Darwin ARM64, 64 bytes on Windows ARM64, 64 bytes on Darwin x86-64 or 144 bytes on Windows x86-64 below the entry stack pointer. Reserve the x86-64 return slot and native stack separately.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_udp_socket`, local to its object.
- OS: macOS, Windows.
- Convention: the core ABI passes one context pointer in x0 or rdi. Calls to named OS boundaries use the native ABI. No supplied pointer survives the invocation.
- Argument order: `context`.

## Function does

- Opens the socket, then macOS: `libp2p_shell_prepare`; Windows: `libp2p_shell_nonblock`, then `libp2p_shell_no_connreset`.
- Closes it again when `libp2p_shell_prepare` or `libp2p_shell_nonblock` fails.

### Limits

- Stack of its own: 304 bytes on macOS x86-64, 144 bytes on macOS ARM64, 112 bytes on Windows x86-64, 112 bytes on Windows ARM64 (x86-64 return address included). OS calls add their own.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_udp_socket`, local to its object.
- OS: macOS, Windows.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention. It returns the socket, or minus the error number, not a status.
- Argument order: `family`.

## Function `libp2p_shell_no_connreset`

Turns off WSAECONNRESET on a UDP socket.

### Signature

```
libp2p_shell_no_connreset(socket)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `socket` | input | u64 |

### Returns

- Status zero after successful suppression. Status 8 reports a failed native request. The socket creation caller treats this setting as optional.

### Caller must

- Pass an eight-byte aligned buffer containing a Windows socket handle. Provide private stack space with native headroom.
- Hold a Winsock reference. Own any live UDP socket exclusively during the request. The API can reject an invalid handle.

### Function does

- Requests that Winsock stop reporting ICMP port unreachable as WSAECONNRESET on this socket.

### Function never

- Changes the input buffer or closes the socket.
- Registers a callback or leaves a pending operation.

### Effects

- Issues one synchronous WSAIoctl with SIO_UDP_CONNRESET and a four-byte FALSE value. The reporting setting remains unchanged if the request fails.
- The handle, buffer and stack addresses and native success decision are public.

### Limits

- At most 21 modeled steps including the native call.
- The wrapper uses 104 stack bytes on Windows x86-64, including both return addresses, and 32 on Windows ARM64. The native implementation adds its own stack.

### ABI

- Role: L0.
- Symbol: `libp2p_shell_no_connreset`, local to its object.
- OS: Windows.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); OS calls use the native convention.
- Argument order: `socket`.

### Reference

- The [reset reference](../../lean/Reference/ShellNoConnreset.lean) defines the request and outcome. The [Windows boundary](../models/shell-no-connreset.md) records the native assumptions.

### Proofs

- [`Libp2p.ShellNoConnreset.ARM64.equal`](../../lean/Requirements/ShellNoConnresetARM64Equal.lean) covers all nine claims on Windows ARM64.
- [`Libp2p.ShellNoConnreset.X86_64.equal`](../../lean/Requirements/ShellNoConnresetX86_64Equal.lean) covers all nine claims on Windows x86-64.

### Test vectors

- The [Lean cases](../../verification/shell-no-connreset/ReferenceVectors.lean) check full-width handles, prior settings and native outcomes. The [Windows loop probe](../../tests/shell/loop.c) checks repeated calls, invalid sockets and input guard words.

## Type `ShellParams`

The size of a shell context.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `capacity` | u64 | Connection slots: `max_connections` of the node config, 1 to 65536 |
| 8 | `buffer` | u64 | Send buffer bytes of a connection: at least `send_window`, 4096 to 2^30 |

### Rules

- A SEND action never holds more than `send_window` bytes in flight, so a buffer of `send_window` bytes always holds them.


## Type `ShellContext`

The sockets of the shell, in one buffer.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer, set by the caller |
| 8 | `capacity` | u64 | Connection entries |
| 16 | `buffer` | u64 | Send buffer bytes of an entry |
| 24 | `stride` | u64 | Bytes of an entry |
| 32 | `listeners` | u64 | Listening sockets |
| 40 | `listen` | 4 u64 | The listening sockets |
| 72 | `started` | u64 | Windows: 1 when `libp2p_shell_init` started Winsock |
| 80 | `poll` | u64 | Offset of the poll array |
| 88 | `entries` | u64 | Offset of the entries |
| 96 | `udps` | u64 | UDP sockets |
| 104 | `udp` | 4 u64 | The UDP sockets, or -1: the socket ID is the index |
| 136 | `accepting` | 16 u64 | Accepted sockets that wait for ADOPT, or -1 |

### Rules

- Entry i belongs to the connection slot index i of the node state.
- One thread at a time uses a context, with its state.


## Type `ShellEntry`

The socket and send buffer of one connection.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `socket` | u64 | The native socket, or -1 |
| 8 | `handle` | u64: a handle ([`Handle`](node.md#type-handle)) | The connection |
| 16 | `state` | u64 | 0 free, 1 connecting, 2 open |
| 24 | `len` | u64 | Bytes waiting in the send buffer |
| 32 | `data` | `buffer` bytes | The send buffer |

### Rules

- An entry is `stride` bytes: 32, then the buffer rounded up to a multiple of 8.


## Type `ListenResult`

The outcome of `libp2p_shell_listen`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `error` | u64 | 0, or the OS error number |
| 8 | `addr` | [`Address`](node.md#type-address) | The bound address |


## Type `BindResult`

The outcome of `libp2p_shell_bind`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `error` | u64 | 0, or the OS error number |
| 8 | `socket` | u64 | The socket ID for DIAL, DATAGRAM and SEND_DATAGRAM |
| 16 | `addr` | [`Address`](node.md#type-address) | The bound address |


## Test vectors

- The shell loop test ([tests/shell/loop.c](../../tests/shell/loop.c)): two nodes over 127.0.0.1 on each of the 7 targets, over TCP and over QUIC on UDP.
- transport-interop of libp2p/test-plans ([tests/interop/](../../tests/interop/)) with the Linux shell: 56 TCP pairs and 24 quic-v1 pairs on x86-64, ARM64 and RISC-V.
- The live test on Ethereum mainnet ([tests/mainnet/](../../tests/mainnet/)) with the macOS ARM64 shell, over TCP and QUIC.

## Results

<!-- CI generates the tick table for each function here. -->

### `libp2p_shell_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_shell_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_listen`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_bind`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_perform`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_wait`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_clock`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_sockaddr`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_shell_address`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_shell_layout`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_entry`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_shell_event`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_shell_conn_event`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_drop`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_flush`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_move`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_move_any`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_accept`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_poll_set`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_shell_poll_events`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `libp2p_shell_fcntl`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  | ✅ |  |
| ARM64 |  |  | ✅ |  |
| RISC-V |  |  |  |  |

### `libp2p_shell_prepare`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  | ✅ |  |
| ARM64 |  |  | ✅ |  |
| RISC-V |  |  |  |  |

### `libp2p_shell_socket`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  | ✅ | ✅ |  |
| ARM64 |  | ✅ | ✅ |  |
| RISC-V |  |  |  |  |

### `libp2p_shell_accept_one`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  | ✅ | ✅ |  |
| ARM64 |  | ✅ | ✅ |  |
| RISC-V |  |  |  |  |

### `libp2p_shell_wsa_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  | ✅ |  |  |
| ARM64 |  | ✅ |  |  |
| RISC-V |  |  |  |  |

### `libp2p_shell_wsa_end`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  | ✅ |  |  |
| ARM64 |  | ✅ |  |  |
| RISC-V |  |  |  |  |

### `libp2p_shell_nonblock`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  | ✅ |  |  |
| ARM64 |  | ✅ |  |  |
| RISC-V |  |  |  |  |

### `libp2p_shell_poll`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  | ✅ |  |  |
| ARM64 |  | ✅ |  |  |
| RISC-V |  |  |  |  |

### `libp2p_shell_udp_read`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `libp2p_shell_udp_socket`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  | ✅ | ✅ |  |
| ARM64 |  | ✅ | ✅ |  |
| RISC-V |  |  |  |  |

### `libp2p_shell_no_connreset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  | ✅ |  |  |
| ARM64 |  | ✅ |  |  |
| RISC-V |  |  |  |  |
