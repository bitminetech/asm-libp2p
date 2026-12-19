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

theorem oldPosRun (e : Boundary c p s)
    (h : Frame c p s t 51 i j ∧ t.regs.get? .x16 = some (key (-1) (c.q.rows i).score) ∧ t.regs.get? .x17 = some (c.q.floor)) (z : Data c p s t xs)
    (sign : (c.q.floor < 0x8000000000000000)) (limit : ¬(0x7ff0000000000000 < c.q.floor))
    : ∃ u, Segment c.base c.caller t (phase c i j oldPosPath) u ∧
      (Frame c p s u 67 i j ∧ u.regs.get? .x16 = some (key (-1) (c.q.rows i).score) ∧ u.regs.get? .x17 = some (key 0 c.q.floor)) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16,old17⟩ := h
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 51 t) _ (.Regidx 0) (.Regidx 6) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 51 t) = .ok 0#64 _ from rfl) (put6 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 51 t .x6 (18446744073709551615#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=52) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex0
  have v6at1 : m1.regs.get? .x6 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have ex1 := execute_slli63 (prepared c.base 52 m1) _ _ (.Regidx 6) (.Regidx 6)
    (reg6 _ _ ((prepare_read (by decide)).trans v6at1)) (put6 _ _)
  let m2 := advanceRegister c.base 52 m1 .x6 (9223372036854775808#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=53) e .x6 (9223372036854775808#64) rfl (by decide) rfl ex1
  have v17at2 : m2.regs.get? .x17 = some (c.q.floor) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have v6at2 : m2.regs.get? .x6 = some (9223372036854775808#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have ex2 := branch53 e l2 v17at2 v6at2
  have dec2 : (c.q.floor) < (9223372036854775808#64) := by exact sign
  dsimp only at ex2
  rw [if_pos dec2] at ex2
  let m3 := redirect c.base 53 59 m2
  obtain ⟨edge2,l3⟩ := l2.taken (j:=59) e ex2
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 59 m3) _ (.Regidx 0) (.Regidx 6) 2047 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 59 m3) = .ok 0#64 _ from rfl) (put6 _ _)
  rw [BitVec.zero_add] at ex3
  let m4 := advanceRegister c.base 59 m3 .x6 (2047#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=60) e .x6 (2047#64) rfl (by decide) rfl ex3
  have v6at4 : m4.regs.get? .x6 = some (2047#64) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have ex4 := execute_slli52 (prepared c.base 60 m4) _ _ (.Regidx 6) (.Regidx 6)
    (reg6 _ _ ((prepare_read (by decide)).trans v6at4)) (put6 _ _)
  let m5 := advanceRegister c.base 60 m4 .x6 (9218868437227405312#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=61) e .x6 (9218868437227405312#64) rfl (by decide) rfl ex4
  have v6at5 : m5.regs.get? .x6 = some (9218868437227405312#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have v17at5 : m5.regs.get? .x17 = some (c.q.floor) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have ex5 := branch61 e l5 v6at5 v17at5
  have dec5 : ¬((9218868437227405312#64) < (c.q.floor)) := by exact limit
  dsimp only at ex5
  rw [if_neg dec5] at ex5
  let m6 := proceed c.base 61 m5
  obtain ⟨edge5,l6⟩ := l5.fall (j:=62) e rfl ex5
  have ex6 := Observed.RISCV64.execute_addi (prepared c.base 62 m6) _ (.Regidx 0) (.Regidx 6) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 62 m6) = .ok 0#64 _ from rfl) (put6 _ _)
  rw [BitVec.zero_add] at ex6
  let m7 := advanceRegister c.base 62 m6 .x6 (18446744073709551615#64)
  obtain ⟨edge6,l7⟩ := l6.writeReg (j:=63) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex6
  have v6at7 : m7.regs.get? .x6 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have ex7 := execute_slli63 (prepared c.base 63 m7) _ _ (.Regidx 6) (.Regidx 6)
    (reg6 _ _ ((prepare_read (by decide)).trans v6at7)) (put6 _ _)
  let m8 := advanceRegister c.base 63 m7 .x6 (9223372036854775808#64)
  obtain ⟨edge7,l8⟩ := l7.writeReg (j:=64) e .x6 (9223372036854775808#64) rfl (by decide) rfl ex7
  have v17at8 : m8.regs.get? .x17 = some (c.q.floor) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have v6at8 : m8.regs.get? .x6 = some (9223372036854775808#64) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17]
  have ex8 := Observed.RISCV64.execute_add (prepared c.base 64 m8) _ (.Regidx 6) (.Regidx 17) (.Regidx 17) _ _
    (reg17 _ _ ((prepare_read (by decide)).trans v17at8)) (reg6 _ _ ((prepare_read (by decide)).trans v6at8)) (put17 _ _)
  let m9 := advanceRegister c.base 64 m8 .x17 ((c.q.floor) + (9223372036854775808#64))
  obtain ⟨edge8,l9⟩ := l8.writeReg (j:=65) e .x17 ((c.q.floor) + (9223372036854775808#64)) rfl (by decide) rfl ex8
  let m10 := redirect c.base 65 67 m9
  obtain ⟨edge9,l10⟩ := l9.taken (j:=67) e (jump65 e l9)
  refine ⟨m10,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (edge7.recorded rfl (edge8.recorded rfl (edge9.recorded rfl (.done _))))))))))
  · refine ⟨⟨l10,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    all_goals simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,old17,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals try rw [key,SortScore.key,if_pos sign,if_neg limit]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
