import Proofs.SortScoreRISCV64Flow
noncomputable section
namespace Libp2p.SortScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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

variable {xs : List Peer} {k l : Nat} {v : Peer}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

variable {i j : Nat} {x y : Peer}

theorem keepRun (e : Boundary c p s)
    (h : AtOld c p s t 52 i j x (key 0 (c.q.score y))) (z : Data c p s t xs)
    (cmp : ¬(key 0 (c.q.score y) < key (-1) (c.q.score x)))
    : ∃ u, Segment c.base c.caller t (phase c j y keepPath) u ∧
      (AtPhase c p s u (.place i (j+1) x)) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13⟩,⟨old14,old15,old16⟩,old5,old7,old17⟩ := h
  have v17at0 : t.regs.get? .x17 = some (key 0 (c.q.score y)) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  have v16at0 : t.regs.get? .x16 = some (key (-1) (c.q.score x)) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17]
  have ex0 := branch52 e l0 v17at0 v16at0
  have dec0 : ¬(key 0 (c.q.score y)) < (key (-1) (c.q.score x)) := by exact cmp
  dsimp only at ex0
  rw [if_pos dec0] at ex0
  let m1 := redirect c.base 52 59 t
  obtain ⟨edge0,l1⟩ := l0.taken (j:=59) e ex0
  refine ⟨m1,?_,?_,?_⟩
  · exact edge0.recorded rfl (.done _)
  · refine ⟨⟨l1,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
    all_goals simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old5,old7,old17,AtPhase,AtOld,Carry,Common,AtNew,Option.some.injEq,BitVec.add_zero,BitVec.zero_add]
    all_goals first | exact (succWord i).symm | rfl | simp [word,BitVec.add_assoc,cellAddr,previous]
  · exact z.same rfl

end Libp2p.SortScore.RISCV64
