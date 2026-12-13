# Noise output reservation

The local helper uses the core ABI with `libp2p_noise_out(conn, requested, offset) -> status`.
The connection slot and the two independent, eight-byte words are aligned.
On success the helper writes the old used length as the byte offset from
`C_OUT`, advances the used length, and returns zero. Before transport begins
it also advances the raw prefix to the new used length. With transport active,
it preserves the raw prefix.

The connection invariant is `raw ≤ used ≤ 768`. The subtraction
`768 - used` therefore represents the remaining room. Every unsigned
64-bit request is accepted for comparison, including zero. A request greater
than the remaining room returns status one and leaves the connection slot
and result word intact. The helper never touches output payload bytes.

The four production call sites reserve the 34-byte initial frame,
the next two handshake frame sizes, and a multistream message, respectively.
They pass distinct words in their active stack frame and check status before
converting the offset into a pointer.

The prior internal behavior and layout are independently pinned at
`06ce09408395357237795854d354a4c6ce6b7b46`. The Noise frame format uses the
repository's reviewed EthLib Noise source at
`24f2ccdaeb9fb79a4af73c794f856c17c84a16db`. The internal buffer capacity,
offset and raw prefix bookkeeping are specified by the repository's
connection layout and Noise requirements.
