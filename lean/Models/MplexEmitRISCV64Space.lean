import Models.MplexEmitRISCV64Calls
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

def Space (_p : Mapping) (P : Word → Prop) (v : Invocation) (_s : Machine) : Prop :=
  match v.job with
  | .header _ => ∀ a, ((MplexHeader.RISCV64.stackRegion v.stack).Contains a ∨ (MplexHeader.RISCV64.outputRegion v.second).Contains a) → P a
  | .consume res r => ∀ x, (chunk_takeCall v res r).owned x → P x

end Libp2p.MplexEmit.RISCV64
