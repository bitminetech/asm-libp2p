# Multiaddr reference source

The vendored Lean sources are the unchanged dependency closure of
`Multiformats.Multiaddr.Binary` from
[`etheorem/leanp2p@f7ea7f1969a086f0ff0e77dc05e269d08cc42043`](https://github.com/etheorem/leanp2p/tree/f7ea7f1969a086f0ff0e77dc05e269d08cc42043).
The upstream file containing `Multiformats.Multiaddr.toBytes` is
[`packages/codec/multiformats/Multiformats/Multiaddr/Binary.lean`](https://github.com/etheorem/leanp2p/blob/f7ea7f1969a086f0ff0e77dc05e269d08cc42043/packages/codec/multiformats/Multiformats/Multiaddr/Binary.lean).

The upstream source roots are `packages/base/bytes` for `Bytes`,
`packages/codec/varint` for `Varint`, and
`packages/codec/multiformats` for `Multiformats`. The adjacent
`LICENSE` and `NOTICE` are copied from the same commit. The local Lean
4.29.1 compatibility module lives in the sibling `Compat` directory.
