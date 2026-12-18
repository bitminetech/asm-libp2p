import Models.YamuxEmitRISCV64Calls
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

def Space (_p : Mapping) (P : Word → Prop) (v : Invocation) (_s : Machine) : Prop :=
  match v.job with
  | .header _ => ∀ a, (headerArgs v).output.Contains a → P a
  | .consume res r => ∀ x, (chunk_takeCall v res r).owned x → P x

end Libp2p.YamuxEmit.RISCV64
