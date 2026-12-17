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

theorem doneRun (e : Boundary c p s)
    (h : AtPhase c p s t (.outer i)) (z : Data c p s t xs)
    (endList : ¬word i < word c.q.input.length)
    : ∃ u, Segment c.base c.caller t (phase c 0 0 donePath) u ∧
      (Stable p s u ∧ u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64) ∧ Data c p s u xs := by
  obtain ⟨l0,old10,old11,old12,old13⟩ := h
  have v13at0 : t.regs.get? .x13 = some (word i) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have v11at0 : t.regs.get? .x11 = some (word c.q.input.length) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13]
  have ex0 := branch2 e l0 v13at0 v11at0
  have dec0 : ¬(word i) < (word c.q.input.length) := by exact endList
  dsimp only at ex0
  rw [if_pos dec0] at ex0
  let m1 := redirect c.base 2 64 t
  obtain ⟨edge0,l1⟩ := l0.taken (j:=64) e ex0
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 64 m1) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 64 m1) = .ok 0#64 _ from rfl) (put10 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 64 m1 .x10 (0#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=65) e .x10 (0#64) rfl (by decide) rfl ex1
  have link := (l2.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 65 m2) := l2.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 65 m2) c.caller (sequentialTarget c.base 65)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let m3 := returns c.base c.caller m2
  have edge2 : Edge c 65 m2 m3 := l2.step e ret (read_put _ _ _)
  refine ⟨m3,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (.done _)))
  · refine ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_⟩
    exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)).trans
      ((read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans
      ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  · exact z.same rfl

end Libp2p.SortScore.RISCV64
