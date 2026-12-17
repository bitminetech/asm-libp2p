# Shell context initialization

The caller supplies the public layout inputs, addresses and accessible length described in the [pinned shell contract](https://github.com/bitminetech/asm-libp2p/blob/d0ff6e92dff7c1c3531a133f8938891b699d8ea1/docs/reference/shell.md#function-libp2p_shell_init). The initializer calls [ShellLayout](../../lean/Reference/ShellLayout.lean) on a private six-word stack buffer. Invalid configuration takes precedence over insufficient space. Both checks precede every context write.

On success, the four listener slots, four UDP slots, sixteen pending slots and all connection sockets hold the unused value. Listener and UDP counts, connection states and send lengths start at zero. The poll area, handles, send data and padding retain their bytes. The caller must initialize a handle before use and must keep old buffer contents private.

## Ownership and OS effects

No other call or callback may access the borrowed context or stack until return. Distinct calls can use separate storage and share immutable inputs and code. Ordinary user memory supplies stable accesses and nonaliasing physical mappings. The loader must preserve the checked instruction images and direct call destinations. The RISC-V model includes instruction fetch, address translation, register retirement and permitted disjoint peer writes. ARM64 and x86-64 use private memory for the duration of the call.

On Windows, the checked [startup wrapper](shell-wsa-start.md) calls the bound WS2_32 WSAStartup import with version 2.2 and 408 writable bytes. The environment must complete synchronously, preserve the native ABI and retain no access to those bytes. Native stack and exception headroom must be available. A zero result transfers one reference to this context and sets its started flag. Any other result transfers none and returns status 8. The caller discards the partially initialized output. The initializer never invokes a user callback or publishes a socket.

## Public observations

Input words, addresses, sizes, control flow, startup results and acquisition counts are public. Code selection and memory addresses depend on these values. Prior context contents beyond the header never select a branch or address. Callers control invocation timing, prevent partial publication and protect unused storage. The trace covers architectural instructions and named OS transitions. It excludes scheduling, microarchitectural effects and time inside native services.
