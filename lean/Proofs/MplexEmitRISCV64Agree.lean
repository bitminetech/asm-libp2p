import Models.MplexEmitRISCV64Memory
import Proofs.MplexEmitMemory
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

variable {p : Mapping} {P : Word → Prop} {m n : Machine}

theorem Agree.refl (p : Mapping) (P : Word → Prop) (m : Machine) : Agree p P m m :=
  fun _ _ => rfl

theorem Agree.chain {o : Machine} (h : Agree p P m n) (g : Agree p P n o) :
    Agree p P m o := fun x hx => (g x hx).trans (h x hx)

theorem Agree.byte (h : Agree p P m n) (b : Word) (v : BitVec 8) :
    Agree p P ((MsPut.RISCV64.writeByte p) m b v) ((MsPut.RISCV64.writeByte p) n b v) := by
  intro x hx
  simp only [MsPut.RISCV64.writeByte,patchByte,Std.ExtHashMap.getElem?_insert,h x hx]

theorem Agree.physical (h : Agree p P m n) (b : Word) (v : BitVec 8) :
    Agree p P (patchByte m b v) (patchByte n b v) := by
  intro x hx
  simp only [patchByte,Std.ExtHashMap.getElem?_insert,h x hx]

theorem Agree.word (h : Agree p P m n) (b v : Word) :
    Agree p P ((ChunkTake.RISCV64.storeWord p) m b v) ((ChunkTake.RISCV64.storeWord p) n b v) := by
  unfold ChunkTake.RISCV64.storeWord patchWord
  generalize List.range 8 = xs
  induction xs generalizing m n with
  | nil => exact h
  | cons j rest ih => exact ih (h.physical _ _)

theorem Agree.consume {u : Machine} (a : Addresses) (d : Word) (t : ChunkTake.Request)
    (h : Agree p P m u)
    (bytes : ∀ i < (ChunkTake.count t).toNat,
      (fun t => (p.view t).byteAt) m (ChunkTake.source a.state t + MplexEmit.word i) =
      (fun t => (p.view t).byteAt) n (ChunkTake.source a.state t + MplexEmit.word i))
    (marshal : Machine → Machine) (scratch : ∀ {x y}, Agree p P x y → Agree p P x (marshal y)) :
    Agree p P ((writer p a).consume m d t)
      (ChunkTake.reference ((fun t => (p.view t).byteAt) n) (MsPut.RISCV64.writeByte p) (ChunkTake.RISCV64.storeWord p) marshal a.state a.args d t u) :=
  consume_congr (fun hh => hh.byte) (fun hh => hh.word) h a.state a.args d t _ _ bytes marshal scratch

end Libp2p.MplexEmit.RISCV64
