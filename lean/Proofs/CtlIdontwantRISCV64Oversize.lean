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

theorem simOversize {n : Nat} {k : Word} {a : Word} (e : Boundary c p s) (_h : Fits c.q n)
    (inv : Inv prev z c p s t n (.parsed k a)) (h0 : k ≠ 0) (h1 : k &&& 7 ≠ 0) (h2 : word c.q.input.length - word n < a) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.oversize,n⟩) u ∧ Inv prev z c p s u 0 (.report invalid) := by
  have l0 : Live c p s t 32 := inv.live
  obtain ⟨old13,old28,old29,old15⟩ := inv.regs
  have v29at0 : t.regs.get? .x29 = some (k) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex0 := branch32 e l0 v29at0
  have dec0 : (k) ≠ (0#64) := by exact h0
  dsimp only at ex0
  rw [if_pos dec0] at ex0
  let m1 := redirect c.base 32 64 t
  obtain ⟨edge0,l1⟩ := l0.taken (j:=64) e ex0
  have v29at1 : m1.regs.get? .x29 = some (k) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 64 m1) _ (.Regidx 29) (.Regidx 16) 0 _
    (reg29 _ _ ((prepare_read (by decide)).trans v29at1)) (put16 _ _)
  let m2 := advanceRegister c.base 64 m1 .x16 ((k) + 0#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=65) e .x16 ((k) + 0#64) rfl (by decide) rfl ex1
  have v16at2 : m2.regs.get? .x16 = some ((k) + 0#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex2 := ShellSize.RISCV64.execute_andi (prepared c.base 65 m2) _ (.Regidx 16) (.Regidx 16) 7 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at2)) (put16 _ _)
  let m3 := advanceRegister c.base 65 m2 .x16 (((k) + 0#64) &&& 7#64)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=66) e .x16 (((k) + 0#64) &&& 7#64) rfl (by decide) rfl ex2
  have v16at3 : m3.regs.get? .x16 = some (((k) + 0#64) &&& 7#64) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex3 := branch66 e l3 v16at3
  have dec3 : ¬((((k) + 0#64) &&& 7#64) = (0#64)) := by simpa only [BitVec.add_zero] using h1
  dsimp only at ex3
  rw [if_neg dec3] at ex3
  let m4 := proceed c.base 66 m3
  obtain ⟨edge3,l4⟩ := l3.fall (j:=67) e rfl ex3
  have v28at4 : m4.regs.get? .x28 = some (word c.q.input.length) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have v13at4 : m4.regs.get? .x13 = some (word n) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex4 := Observed.RISCV64.execute_sub (prepared c.base 67 m4) _ (.Regidx 13) (.Regidx 28) (.Regidx 28) _ _
    (reg28 _ _ ((prepare_read (by decide)).trans v28at4)) (reg13 _ _ ((prepare_read (by decide)).trans v13at4)) (put28 _ _)
  let m5 := advanceRegister c.base 67 m4 .x28 ((word c.q.input.length) - (word n))
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=68) e .x28 ((word c.q.input.length) - (word n)) rfl (by decide) rfl ex4
  have v28at5 : m5.regs.get? .x28 = some ((word c.q.input.length) - (word n)) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have v15at5 : m5.regs.get? .x15 = some (a) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex5 := branch68 e l5 v28at5 v15at5
  have dec5 : ((word c.q.input.length) - (word n)) < (a) := by exact h2
  dsimp only at ex5
  rw [if_pos dec5] at ex5
  let m6 := redirect c.base 68 76 m5
  obtain ⟨edge5,l6⟩ := l5.taken (j:=76) e ex5
  have ex6 := Observed.RISCV64.execute_addi (prepared c.base 76 m6) _ (.Regidx 0) (.Regidx 28) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 76 m6) = .ok 0#64 _ from rfl) (put28 _ _)
  rw [BitVec.zero_add] at ex6
  let m7 := advanceRegister c.base 76 m6 .x28 (18446744073709551615#64)
  obtain ⟨edge6,l7⟩ := l6.writeReg (j:=77) e .x28 (18446744073709551615#64) rfl (by decide) rfl ex6
  let m8 := redirect c.base 77 79 m7
  obtain ⟨edge7,l8⟩ := l7.taken (j:=79) e (jump77 e l7)
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 79 m8) _ (.Regidx 0) (.Regidx 29) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 79 m8) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex8
  let m9 := advanceRegister c.base 79 m8 .x29 (0#64)
  obtain ⟨edge8,l9⟩ := l8.writeReg (j:=80) e .x29 (0#64) rfl (by decide) rfl ex8
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 80 m9) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 80 m9) = .ok 0#64 _ from rfl) (put14 _ _)
  rw [BitVec.zero_add] at ex9
  let m10 := advanceRegister c.base 80 m9 .x14 (0#64)
  obtain ⟨edge9,l10⟩ := l9.writeReg (j:=81) e .x14 (0#64) rfl (by decide) rfl ex9
  have ex10 := Observed.RISCV64.execute_addi (prepared c.base 81 m10) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 81 m10) = .ok 0#64 _ from rfl) (put15 _ _)
  rw [BitVec.zero_add] at ex10
  let m11 := advanceRegister c.base 81 m10 .x15 (0#64)
  obtain ⟨edge10,l11⟩ := l10.writeReg (j:=82) e .x15 (0#64) rfl (by decide) rfl ex10
  have ex11 := Observed.RISCV64.execute_addi (prepared c.base 82 m11) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 82 m11) = .ok 0#64 _ from rfl) (put13 _ _)
  rw [BitVec.zero_add] at ex11
  let m12 := advanceRegister c.base 82 m11 .x13 (0#64)
  obtain ⟨edge11,l12⟩ := l11.writeReg (j:=83) e .x13 (0#64) rfl (by decide) rfl ex11
  refine ⟨m12,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (edge7.recorded rfl (edge8.recorded rfl (edge9.recorded rfl (edge10.recorded rfl (edge11.recorded rfl (.done _))))))))))))
  refine ⟨l12,?_,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,nextIndex n]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.CtlIdontwant.RISCV64
