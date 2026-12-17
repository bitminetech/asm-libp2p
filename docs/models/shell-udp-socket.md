# UDP socket construction

## Sources and boundary

The [pinned shell requirements](https://github.com/bitminetech/asm-libp2p/blob/ebbcbb0b0edc61bb8ac8e9cc6f87f65f23881b12/docs/reference/shell.md#function-libp2p_shell_udp_socket) and the [macOS 11.0 and Windows 10 profiles](https://github.com/bitminetech/asm-libp2p/blob/ebbcbb0b0edc61bb8ac8e9cc6f87f65f23881b12/platform/deps.sh#L12-L13) define the named library operations. The [interface](../reference/shell.md#function-libp2p_shell_udp_socket) specifies the aligned resource context. The [reference](../../lean/Reference/ShellUdpSocket.lean) requests a UDP socket with native type 2 and protocol zero on Darwin or 17 on Windows. The input native family fits an int.

The initial operation reserves all storage before acquisition. The OS either returns a fresh, unbound socket without pending work or signals failure. Darwin returns a signed 32-bit descriptor. Winsock returns a full-width SOCKET. The OS profile assumes valid handles lie in the nonnegative signed 64-bit range, the invalid sentinel is all ones, and errors are nonzero 32-bit values. The constructor reads the calling thread's error before any other API call on failure. Darwin supplies an aligned, readable thread errno cell through __error. The contract allows changes to that runtime cell. Windows supplies the low 32 bits through WSAGetLastError. Native calls may change volatile registers, runtime state and, on Windows x86-64, the home area.

## Ownership and effects

The model assumes a serialized calling thread, an initialized Winsock session on Windows and ordinary synchronous completion. The native operations may block. They make no callbacks, retain no user pointers and schedule no pending access. The fresh socket remains private through [Darwin preparation](shell-prepare.md) or [Winsock nonblocking setup](shell-nonblock.md). Windows then attempts [UDP reset suppression](shell-no-connreset.md). The socket stays open on either suppression result. A socket that fails mandatory setup is closed once. The profile assumes close or closesocket releases this fresh, unshared, non-lingering socket without interruption or retry. The return value from close cannot overwrite the saved failure. Socket creation failure never reaches close.

## Verification

The ARM64 and x86-64 proofs trace the instructions and data accesses through each call and return. They instantiate each callee's entry requirements and compose its checked execution with the continuation. All arguments, layouts, handles, errors and response choices are public. Each bounded execution takes at most 100 modeled steps on Darwin or 80 on Windows, counting a named call response as one step. The bound excludes runtime internals and scheduler delays.

The [binding check](../../verification/shell-udp-socket/check-linked.py) compares the exported bytes against the loop image and validates production caller setup, return loads, nested code, native veneers and import slots. Trusted components include the pinned instruction semantics and decoder, LLVM extraction, OS behavior, loader resolution and immutable executable mappings. The [reference vectors](../../verification/shell-udp-socket/ReferenceVectors.lean) exercise native errors, socket width, ownership and setup outcomes. The loop probe calls the actual entry alias for accepted and rejected families.
