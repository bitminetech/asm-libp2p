import Proofs.MplexEmitRISCV64Agree
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable {p : Mapping} {P : Word → Prop} {m n : Machine}

def Private (p : Mapping) (P : Word → Prop) (b : Word) :=
  ∀ z v, Agree p P z ((ChunkTake.RISCV64.storeWord p) z b v)

theorem Agree.localStore (h : Agree p P m n) {x : Word} (loc : Private p P x) (v : Word) :
    Agree p P m ((ChunkTake.RISCV64.storeWord p) n x v) := h.chain (loc n v)


end Libp2p.MplexEmit.RISCV64
