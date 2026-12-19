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

theorem newNegRun (e : Boundary c p s)
    (h : Frame c p s t 34 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).score)) (z : Data c p s t xs)
    (sign : ¬((c.q.rows i).score < 0x8000000000000000)) (limit : ¬(0xfff0000000000000 < (c.q.rows i).score))
    : ∃ u, Segment c.base c.caller t (phase c i j newNegPath) u ∧
      (Frame c p s u 50 i j ∧ u.regs.get? .x16 = some (key (-1) (c.q.rows i).score)) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16⟩ := h
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 34 t) _ (.Regidx 0) (.Regidx 6) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 34 t) = .ok 0#64 _ from rfl) (put6 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 34 t .x6 (18446744073709551615#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=35) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex0
  have v6at1 : m1.regs.get? .x6 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex1 := execute_slli63 (prepared c.base 35 m1) _ _ (.Regidx 6) (.Regidx 6)
    (reg6 _ _ ((prepare_read (by decide)).trans v6at1)) (put6 _ _)
  let m2 := advanceRegister c.base 35 m1 .x6 (9223372036854775808#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=36) e .x6 (9223372036854775808#64) rfl (by decide) rfl ex1
  have v16at2 : m2.regs.get? .x16 = some ((c.q.rows i).score) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v6at2 : m2.regs.get? .x6 = some (9223372036854775808#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex2 := branch36 e l2 v16at2 v6at2
  have dec2 : ¬(((c.q.rows i).score) < (9223372036854775808#64)) := by exact sign
  dsimp only at ex2
  rw [if_neg dec2] at ex2
  let m3 := proceed c.base 36 m2
  obtain ⟨edge2,l3⟩ := l2.fall (j:=37) e rfl ex2
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 37 m3) _ (.Regidx 0) (.Regidx 6) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 37 m3) = .ok 0#64 _ from rfl) (put6 _ _)
  rw [BitVec.zero_add] at ex3
  let m4 := advanceRegister c.base 37 m3 .x6 (18446744073709551615#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=38) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex3
  have v6at4 : m4.regs.get? .x6 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex4 := execute_slli52 (prepared c.base 38 m4) _ _ (.Regidx 6) (.Regidx 6)
    (reg6 _ _ ((prepare_read (by decide)).trans v6at4)) (put6 _ _)
  let m5 := advanceRegister c.base 38 m4 .x6 (18442240474082181120#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=39) e .x6 (18442240474082181120#64) rfl (by decide) rfl ex4
  have v6at5 : m5.regs.get? .x6 = some (18442240474082181120#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v16at5 : m5.regs.get? .x16 = some ((c.q.rows i).score) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex5 := branch39 e l5 v6at5 v16at5
  have dec5 : ¬((18442240474082181120#64) < ((c.q.rows i).score)) := by exact limit
  dsimp only at ex5
  rw [if_neg dec5] at ex5
  let m6 := proceed c.base 39 m5
  obtain ⟨edge5,l6⟩ := l5.fall (j:=40) e rfl ex5
  have v16at6 : m6.regs.get? .x16 = some ((c.q.rows i).score) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex6 := Observed.RISCV64.execute_sub (prepared c.base 40 m6) _ (.Regidx 16) (.Regidx 0) (.Regidx 16) _ _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 40 m6) = .ok 0#64 _ from rfl) (reg16 _ _ ((prepare_read (by decide)).trans v16at6)) (put16 _ _)
  let m7 := advanceRegister c.base 40 m6 .x16 ((0#64) - ((c.q.rows i).score))
  obtain ⟨edge6,l7⟩ := l6.writeReg (j:=41) e .x16 ((0#64) - ((c.q.rows i).score)) rfl (by decide) rfl ex6
  let m8 := redirect c.base 41 50 m7
  obtain ⟨edge7,l8⟩ := l7.taken (j:=50) e (jump41 e l7)
  refine ⟨m8,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (edge7.recorded rfl (.done _))))))))
  · refine ⟨⟨l8,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals try rw [key,SortScore.key,if_neg sign,if_neg limit]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
