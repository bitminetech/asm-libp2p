import Proofs.FanoutListRISCV64BoardFlow
noncomputable section
namespace Libp2p.Candidates.RISCV64.OnBoard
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

variable {xs : List Index} {k l : Nat} {v : Index}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

variable {i j : Nat}

theorem cmpRun (e : Boundary c p s)
    (h : Frame c p s t 67 i j ∧ t.regs.get? .x16 = some (key (-1) (c.q.rows i).score) ∧ t.regs.get? .x17 = some (key 0 c.q.floor)) (z : Data c p s t xs)
    (branch : ¬(key (-1) (c.q.rows i).score < key 0 c.q.floor))
    : ∃ u, Segment c.base c.caller t (phase c i j cmpPath) u ∧
      (Frame c p s u 68 i j) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16,old17⟩ := h
  have v16at0 : t.regs.get? .x16 = some (key (-1) (c.q.rows i).score) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have v17at0 : t.regs.get? .x17 = some (key 0 c.q.floor) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have ex0 := branch67 e l0 v16at0 v17at0
  have dec0 : ¬((key (-1) (c.q.rows i).score) < (key 0 c.q.floor)) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex0
  rw [if_neg dec0] at ex0
  let m1 := proceed c.base 67 t
  obtain ⟨edge0,l1⟩ := l0.fall (j:=68) e rfl ex0
  refine ⟨m1,?_,?_,?_⟩
  · exact edge0.recorded rfl (.done _)
  · refine ⟨l1,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl
theorem cmpOther (e : Boundary c p s)
    (h : Frame c p s t 67 i j ∧ t.regs.get? .x16 = some (key (-1) (c.q.rows i).score) ∧ t.regs.get? .x17 = some (key 0 c.q.floor)) (z : Data c p s t xs)
    (branch : ¬(¬(key (-1) (c.q.rows i).score < key 0 c.q.floor)))
    : ∃ u, Segment c.base c.caller t (phase c i j cmpPath) u ∧
      (Frame c p s u 72 i j) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16,old17⟩ := h
  have v16at0 : t.regs.get? .x16 = some (key (-1) (c.q.rows i).score) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have v17at0 : t.regs.get? .x17 = some (key 0 c.q.floor) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have ex0 := branch67 e l0 v16at0 v17at0
  have dec0 : (key (-1) (c.q.rows i).score) < (key 0 c.q.floor) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex0
  rw [if_pos dec0] at ex0
  let m1 := redirect c.base 67 72 t
  obtain ⟨edge0,l1⟩ := l0.taken (j:=72) e ex0
  refine ⟨m1,?_,?_,?_⟩
  · exact edge0.recorded rfl (.done _)
  · refine ⟨l1,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
