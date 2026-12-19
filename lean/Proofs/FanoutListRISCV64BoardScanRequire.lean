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

theorem requireRun (e : Boundary c p s)
    (h : Frame c p s t 16 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).flags)) (z : Data c p s t xs)
    (branch : (c.q.rows i).flags &&& 1 ≠ 0)
    : ∃ u, Segment c.base c.caller t (phase c i j requirePath) u ∧
      (Frame c p s u 18 i j) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16⟩ := h
  have v16at0 : t.regs.get? .x16 = some ((c.q.rows i).flags) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex0 := ShellSize.RISCV64.execute_andi (prepared c.base 16 t) _ (.Regidx 16) (.Regidx 16) 1 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at0)) (put16 _ _)
  let m1 := advanceRegister c.base 16 t .x16 (((c.q.rows i).flags) &&& 1#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=17) e .x16 (((c.q.rows i).flags) &&& 1#64) rfl (by decide) rfl ex0
  have v16at1 : m1.regs.get? .x16 = some (((c.q.rows i).flags) &&& 1#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex1 := branch17 e l1 v16at1
  have dec1 : ¬((((c.q.rows i).flags) &&& 1#64) = (0#64)) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 17 m1
  obtain ⟨edge1,l2⟩ := l1.fall (j:=18) e rfl ex1
  refine ⟨m2,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (.done _))
  · refine ⟨l2,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl
theorem requireOther (e : Boundary c p s)
    (h : Frame c p s t 16 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).flags)) (z : Data c p s t xs)
    (branch : ¬((c.q.rows i).flags &&& 1 ≠ 0))
    : ∃ u, Segment c.base c.caller t (phase c i j requirePath) u ∧
      (Frame c p s u 72 i j) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16⟩ := h
  have v16at0 : t.regs.get? .x16 = some ((c.q.rows i).flags) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex0 := ShellSize.RISCV64.execute_andi (prepared c.base 16 t) _ (.Regidx 16) (.Regidx 16) 1 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at0)) (put16 _ _)
  let m1 := advanceRegister c.base 16 t .x16 (((c.q.rows i).flags) &&& 1#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=17) e .x16 (((c.q.rows i).flags) &&& 1#64) rfl (by decide) rfl ex0
  have v16at1 : m1.regs.get? .x16 = some (((c.q.rows i).flags) &&& 1#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex1 := branch17 e l1 v16at1
  have dec1 : (((c.q.rows i).flags) &&& 1#64) = (0#64) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 17 72 m1
  obtain ⟨edge1,l2⟩ := l1.taken (j:=72) e ex1
  refine ⟨m2,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (.done _))
  · refine ⟨l2,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
