# Accepting one pending socket

The [reference](../../lean/Reference/ShellAcceptPending.lean) uses the [shell contract](../reference/shell.md#function-libp2p_shell_accept), [native acceptance helper](../../lean/Reference/ShellAcceptOne.lean) and [peer address conversion](../../lean/Reference/ShellAddress.lean). The listener argument points to a listener word at offset 40 + 8 times its index in the context. Sixteen pending words begin at offset 136. All bits set denotes an empty word. The caller supplies aligned mapped storage, keeps the context separate from the event list, stack and code, and excludes concurrent access to these resources. The list begins with its extent, offset 24 and a multiple-of-eight published count within the extent.

## Service assumptions

Linux uses accept4 with SOCK_NONBLOCK and SOCK_CLOEXEC. Darwin and Winsock use the verified accept helper and its native configuration and cleanup rules. Each acceptance attempt passes 128 bytes of stack storage with length initialized to 128. Native services run synchronously under the target ABI and retain no pointers. The service contracts specify stack and memory permissions, imported code, register preservation, reply storage and the permitted OS effects. A nonnegative token must identify a live socket with its sign bit clear. A negative result signals failure.

## Publication

The first vacant slot and 56 free event bytes are prerequisites for an attempt. After a successful attempt, the shell asks for TCP_NODELAY with a four-byte integer one. It ignores the option status. It clears the four output address words, calls the address converter and stores the token in the reserved slot. The seven event words hold size 56, kind 1, token, family, port and two IP words. The count increases last. An unrecognized peer address leaves the cleared words in place.

## Observations

List capacity, slot occupancy, handles, service errors and peer fields are public. The search visits at most sixteen entries and stops at the first free one. The target proofs track the instruction and memory traces up to each call and after each permitted reply. The [binary check](../../verification/shell-accept/check-linked.py) binds the function image to the linked call targets. Time spent inside native services is outside the instruction model.
