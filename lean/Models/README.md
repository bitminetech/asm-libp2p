# ISA model pins

These are the model versions used by asm-discv5, commit
`9ae6457308711f096d360a57705fbfb555f45f87`:

- x86lean `2a32a6ec0b5ddfe625f3720ac647082830390917`
- google-deepmind/code-verification `b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`
- opencompl/sail-riscv-lean `51c635c460125ac87955d061fcd902ce03b8011f`
- rems-project/lean-sail `079463134b9c50450b8393e1566a09fc492a34d9`

`SailPlatform/LeanRV64D/RiscvExtras.lean` and `Proofs/Baseline.lean` are
unchanged from that asm-discv5 commit. No target proof is claimed by this setup.

## Remote build cache

The verification workspace builds with Lean 4.29.1 and the exact dependency
revisions above. For a fresh remote workspace, use `lake build X86.Semantics
Arm64.Trusted.ISA.Semantics RISCV64Platform` after `git submodule update
--init` and `lake update`; use the remote host's `slot-run.sh` for resource
scheduling. A cache from another workspace may be read only when its Lean
version, dependency revisions and build configuration match. For example,
the current isolated `libp2p-varint-len/asm-libp2p/.lake` holds x86 and
RISC-V modules, and `libp2p-varint-put/.lake/build/lib/lean` holds ARM64.
A cache is only a build optimization; CI rebuilds and kernel replays the proof
closure and must not treat a cache hit as evidence of source identity.
