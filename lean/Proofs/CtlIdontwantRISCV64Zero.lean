import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlIdontwantRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 120}

variable {prev : Word} {z : Machine}

theorem simZero {n : Nat} {a : Word} (e : Boundary c p s) (_h : Fits c.q n)
    (inv : Inv prev z c p s t n (.parsed 0 a)) (h0 : a < 8) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.zero,n⟩) u ∧ Inv prev z c p s u 0 (.report invalid) := by
  have l0 : Live c p s t 32 := inv.live
  obtain ⟨old13,old28,old29,old15⟩ := inv.regs
  have v29at0 : t.regs.get? .x29 = some (0) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex0 := branch32 e l0 v29at0
  have dec0 : ¬((0) ≠ (0#64)) := by decide
  dsimp only at ex0
  rw [if_neg dec0] at ex0
  let m1 := proceed c.base 32 t
  obtain ⟨edge0,l1⟩ := l0.fall (j:=33) e rfl ex0
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 33 m1) _ (.Regidx 0) (.Regidx 5) 8 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 33 m1) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 33 m1 .x5 (8#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=34) e .x5 (8#64) rfl (by decide) rfl ex1
  have v15at2 : m2.regs.get? .x15 = some (a) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have v5at2 : m2.regs.get? .x5 = some (8#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex2 := branch34 e l2 v15at2 v5at2
  have dec2 : (a) < (8#64) := by exact h0
  dsimp only at ex2
  rw [if_pos dec2] at ex2
  let m3 := redirect c.base 34 76 m2
  obtain ⟨edge2,l3⟩ := l2.taken (j:=76) e ex2
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 76 m3) _ (.Regidx 0) (.Regidx 28) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 76 m3) = .ok 0#64 _ from rfl) (put28 _ _)
  rw [BitVec.zero_add] at ex3
  let m4 := advanceRegister c.base 76 m3 .x28 (18446744073709551615#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=77) e .x28 (18446744073709551615#64) rfl (by decide) rfl ex3
  let m5 := redirect c.base 77 79 m4
  obtain ⟨edge4,l5⟩ := l4.taken (j:=79) e (jump77 e l4)
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 79 m5) _ (.Regidx 0) (.Regidx 29) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 79 m5) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex5
  let m6 := advanceRegister c.base 79 m5 .x29 (0#64)
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=80) e .x29 (0#64) rfl (by decide) rfl ex5
  have ex6 := Observed.RISCV64.execute_addi (prepared c.base 80 m6) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 80 m6) = .ok 0#64 _ from rfl) (put14 _ _)
  rw [BitVec.zero_add] at ex6
  let m7 := advanceRegister c.base 80 m6 .x14 (0#64)
  obtain ⟨edge6,l7⟩ := l6.writeReg (j:=81) e .x14 (0#64) rfl (by decide) rfl ex6
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 81 m7) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 81 m7) = .ok 0#64 _ from rfl) (put15 _ _)
  rw [BitVec.zero_add] at ex7
  let m8 := advanceRegister c.base 81 m7 .x15 (0#64)
  obtain ⟨edge7,l8⟩ := l7.writeReg (j:=82) e .x15 (0#64) rfl (by decide) rfl ex7
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 82 m8) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 82 m8) = .ok 0#64 _ from rfl) (put13 _ _)
  rw [BitVec.zero_add] at ex8
  let m9 := advanceRegister c.base 82 m8 .x13 (0#64)
  obtain ⟨edge8,l9⟩ := l8.writeReg (j:=83) e .x13 (0#64) rfl (by decide) rfl ex8
  refine ⟨m9,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (edge7.recorded rfl (edge8.recorded rfl (.done _)))))))))
  refine ⟨l9,?_,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,nextIndex n]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.CtlIdontwant.RISCV64
