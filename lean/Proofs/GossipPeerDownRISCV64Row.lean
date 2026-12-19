import Proofs.GossipPeerDownRISCV64Counters
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




variable {cell topic count : Word} {row : Row}


theorem finishDelta (e : Boundary c p s) (occ : c.a.atRow cell topic row) :
    Delta p (changed c) t (finishRow (storeWord p) cell topic row t) := by
  have step {m n : Machine} (d : Delta p (changed c) m n) (x v : Word)
      (w : rowWrite cell topic x) : Delta p (changed c) m (storeWord p n x v) :=
    d.word e (.inr (Args.changing occ w))
      (fun j hj => .inr ⟨x,Args.changing occ w,j,hj,rfl⟩) v
  have d1 := step (Delta.refl p (changed c) t) (topic+312) (peers row) (by simp [rowWrite])
  have d2 := step d1 (topic+296) (fanout row) (by simp [rowWrite])
  have d3 := step d2 cell 0 (by simp [rowWrite])
  unfold finishRow
  split
  · exact step d3 topic 0 (by simp [rowWrite])
  · exact d3

end Libp2p.GossipPeerDown.RISCV64
