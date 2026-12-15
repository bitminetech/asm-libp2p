import Proofs.McDropTailRISCV64Stack
noncomputable section
namespace Libp2p.McDropTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

set_option maxHeartbeats 420000
theorem delete (e : Boundary c p s) (nz : c.q.used ≠ 0) (h : ToDel c p s t) :
    ∃ u, IdxDel.RISCV64.Run c.del t u ∧ Resume c p s u := by
  have d := delEntry e nz h
  obtain ⟨u,run,st,pc,status,mem⟩ := IdxDel.RISCV64.verified d
  obtain ⟨base,_,_,sp,_,_,_,m⟩ := h
  have idx : Frame p c.del.owned t u := by
    intro a ha
    rw [mem]
    exact IdxDel.RISCV64.footprint d a ha
  refine ⟨u,run,base.trans (delStable st),pc,(st.registers .x2 rfl).trans sp,status,?_,?_,?_⟩
  · rw [result,reference,if_neg nz]
    refine mem.trans ?_
    have eq := SeenDropTail.RISCV64.eraseEq (t:=t) (s:=counted c p s) p c.q.del (cells c.state c.q) m
    simpa only [IdxDel.RISCV64.result,Call.del,counted,marked,released,retireRow,id] using eq
  · exact (((countFrame e).change m).weaken (fun _ x => Or.inl x)).trans
      (idx.weaken (fun _ x => Or.inr x))
  · have clear : Frame p c.changed (released c p s) (marked c p s) :=
      (writeFrame e (.inr (.inl rfl)) _).weaken (fun _ x => .inl (.inr (.inl x)))
    have cnt : Frame p c.changed (marked c p s) (counted c p s) :=
      (writeFrame e (.inr (.inr rfl)) _).weaken (fun _ x => .inl (.inr (.inr x)))
    have all := (clear.trans (cnt.change m)).trans (idx.weaken (fun _ x => .inr x))
    exact (stackKeep e (.inr (.inr rfl)) all).trans (spilled e).2.2

end Libp2p.McDropTail.RISCV64
