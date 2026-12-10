# EthLib import

`EthLib/Networking/Encoding/Varint.lean` and `Uvarint.lean` are unchanged
from [ethereum/EthLib](https://github.com/ethereum/EthLib) commit
`1db5572e8a2fe0b0404741f619511cb9f2a496ef`. The upstream project declares
Lean 4.36.0; these two modules and their local adapter compile on the pinned
Lean 4.29.1 used by the shared ISA models. They have no other EthLib imports.
