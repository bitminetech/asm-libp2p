# Yamux source pin

The following files are unchanged copies from
[EthLib@1db5572e8a2fe0b0404741f619511cb9f2a496ef](https://github.com/ethereum/EthLib/tree/1db5572e8a2fe0b0404741f619511cb9f2a496ef).
SHA-256 hashes:

```
0ef215d06b09251c05a303ca4c6e0715ca88c4a64c58104334ccdaa63217858e  EthLib/Networking/Libp2p/Yamux.lean
194c3fedfeb3ea122144e086bd7e8e87ea1d8d7be6f28ea4fb6584811328f18f  EthLib/Networking/Encoding/ByteReader.lean
79237e22bd0686015131334e403955e5b2e178dd89d391cb20aeede85fd92cfd  EthLib/Base/ByteOrder.lean
2dfdb04016ba5e7516e3740e99ff9f2238c572e3df3896c851376bf35481984b  EthLib/Base/Bytes.lean
```

This revision pins Lean 4.36.0. Its `Bytes.lean` does not compile unchanged
under Lean 4.29.1 because that toolchain lacks `dite_eq_left` and
`dite_eq_right`. The full verification project therefore needs a compatible
pinned toolchain and ISA-model closure before any Yamux `equal` claim can be
checked.
