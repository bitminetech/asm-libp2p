# SHA-256 proof dependency

The source closure in `lean/{Models,Proofs,Reference}` comes from
[asm-crypto at 8c7e8816](https://github.com/bitminetech/asm-crypto/tree/8c7e8816e8c944af1466436bec37b45c7d4bf750/lean)
under its [MIT license](LICENSE). The executable dependency remains
[6df4597f](https://github.com/bitminetech/asm-crypto/tree/6df4597fa0c3584d5eef4f89cbc647797316853d/asm/core).
The two revisions contain identical scalar SHA-256 assembly on each ISA.
Each caller must check the entire linked image, including the constants,
against the ISA-specific array used by the proof.

The three files under `lean/EthLib` come from the pinned asm-crypto tree
under `lean/Imports/ethlib`. They contain the unmodified CC0
[EthLib padding and SHA-256 reference](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Hash/Sha256.lean)
and [FIPS conformance proof](https://github.com/ethereum/EthLib/blob/784bccaf1632af158cbe8fd7c056137cfd6c47b8/EthLib/Cryptography/Proofs/Hash/Sha256.lean).
The existing reviewed EthLib.Base.Bytes compatibility import supplies the
shared byte representation. The hash and padding sources match the ones
under verification/noise-nonce byte for byte.

## Import and replay

`prepare.py` checks the source manifest and dependency pin before staging a
separate module tree. It prefixes asm-crypto module names with UpstreamSHA
to avoid colliding with the local baseline. It keeps the original declarations
and namespaces. The adapters in `lean/SHACompat` provide the required Lean
4.29.1 elaboration and library support. They specialize the Sail dispatcher
using definitional simplification, enumerate bounded natural and finite values,
and supply the pointwise trace relation and elementary logical facts.
The ARM64 trace proof restricts simplification to its register hypothesis.
Two imported ARM64 proofs retain unused parameters with the corresponding
linter disabled. These changes leave the statements and instruction semantics
intact. No generated object files are part of this dependency.

The caller checks the native ARM64 and x86-64 equal theorems, the RISC-V
modeled baseline, native first return and scheduled noninterference in the
same pinned ISA environment as its own proofs. The reference input is a
ByteList with an independently established accessible extent. A caller has
to derive every callee entry condition for its actual machine state, including
memory permissions, stack, return site and loaded image. Replay includes the
dependencies of the composed proof.
