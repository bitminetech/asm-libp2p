# Reading a tick

## Sources

The [pinned shell specification](https://github.com/bitminetech/asm-libp2p/blob/ef18adfcf06b64b6d4a87d8aaa19a4b94d2061ae/docs/reference/shell.md#spec), [system imports](https://github.com/bitminetech/asm-libp2p/blob/ef18adfcf06b64b6d4a87d8aaa19a4b94d2061ae/platform/deps.sh) and [Tick layout](../reference/node.md#type-tick) define the OS interface and output. [ShellClock](../../lean/Reference/ShellClock.lean) represents the OS replies as individual words and an array of 32 bytes. Unissued calls and outputs of failed operations do not affect the result.

## Assumptions

The caller establishes the core ABI, a valid return target, exclusive output ownership and the stack and code separation in the [function contract](../reference/shell.md#function-libp2p_shell_clock). The loader maps the [checked image](../../verification/shell-clock/check-linked.py) at its declared base and binds the checked stubs to the named OS services. Page mappings, the ISA profile and access rights remain stable. OS calls terminate synchronously, have no callbacks or pending accesses, and preserve nonvolatile state and memory outside their destination and permitted stack area. Linux also preserves the saved tick pointer across each trap. RISC-V requires integer multiplication and division, ordinary mapped RAM and the declared fetch profile. Peer writes are confined to separately owned RAM.

- Linux uses clock_gettime for monotonic and real time, followed by getrandom with flags zero. The tick's entropy area doubles as temporary timespec storage. A successful timespec has nonnegative seconds and a nanosecond field below one billion. Monotonic microseconds fit in 64 bits. A return other than 32 from getrandom invalidates the output.
- Darwin uses clock_gettime_nsec_np with clock identifiers 6 and 0, then getentropy. A usable time is a nonzero nanosecond count. Only the low 32 bits of the entropy status matter.
- Windows uses QueryPerformanceCounter, QueryPerformanceFrequency, GetSystemTimeAsFileTime and BCryptGenRandom. Successful counters are nonnegative, the frequency is positive, the frequency times one million and the final microsecond quotient fit in 64 bits, and FILETIME is at least the Unix epoch. The first two calls return a nonzero 32-bit BOOL on success. The random source uses a null handle and system-preferred RNG flag 2. A zero 32-bit status indicates success.

The time and randomness guarantees come from the environment. The proof covers conversion and copying, including truncation toward zero. It makes no statistical claim about entropy. The OS owns its internal clock and RNG state. Sampling publishes no durable application state, event or resource transfer.

## Observations

Time values, OS statuses, call selection, addresses and sizes are public. The returned random bytes are secret and can appear only in the caller's designated output. The caller controls invocation timing and protects or clears that output on both success and failure. The model allows timing differences for public clock arithmetic, including integer division. Secret entropy is written only by the last OS operation and never loaded by the function. Native internals, scheduling, caches and speculation are outside the instruction trace claim.
