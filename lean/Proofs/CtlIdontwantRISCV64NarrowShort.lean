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

theorem simNarrowShort {n : Nat} {a : Word} (e : Boundary c p s) (_h : Fits c.q n)
    (inv : Inv prev z c p s t n (.parsed 0 a)) (h0 : ¬ a < 8) (h1 : a &&& 7 ≠ 0) (h2 : a &&& 7 ≠ 2) (h3 : a &&& 7 ≠ 1) (h4 : a &&& 7 = 5) (h5 : word c.q.input.length - word n < 4) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.narrowShort,n⟩) u ∧ Inv prev z c p s u 0 (.report invalid) := by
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
  have dec2 : ¬((a) < (8#64)) := by exact h0
  dsimp only at ex2
  rw [if_neg dec2] at ex2
  let m3 := proceed c.base 34 m2
  obtain ⟨edge2,l3⟩ := l2.fall (j:=35) e rfl ex2
  have v15at3 : m3.regs.get? .x15 = some (a) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 35 m3) _ (.Regidx 15) (.Regidx 29) 0 _
    (reg15 _ _ ((prepare_read (by decide)).trans v15at3)) (put29 _ _)
  let m4 := advanceRegister c.base 35 m3 .x29 ((a) + 0#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=36) e .x29 ((a) + 0#64) rfl (by decide) rfl ex3
  have v15at4 : m4.regs.get? .x15 = some (a) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 36 m4) _ (.Regidx 15) (.Regidx 16) 0 _
    (reg15 _ _ ((prepare_read (by decide)).trans v15at4)) (put16 _ _)
  let m5 := advanceRegister c.base 36 m4 .x16 ((a) + 0#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=37) e .x16 ((a) + 0#64) rfl (by decide) rfl ex4
  have v16at5 : m5.regs.get? .x16 = some ((a) + 0#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex5 := ShellSize.RISCV64.execute_andi (prepared c.base 37 m5) _ (.Regidx 16) (.Regidx 16) 7 _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at5)) (put16 _ _)
  let m6 := advanceRegister c.base 37 m5 .x16 (((a) + 0#64) &&& 7#64)
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=38) e .x16 (((a) + 0#64) &&& 7#64) rfl (by decide) rfl ex5
  have v16at6 : m6.regs.get? .x16 = some (((a) + 0#64) &&& 7#64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex6 := branch38 e l6 v16at6
  have dec6 : ¬((((a) + 0#64) &&& 7#64) = (0#64)) := by simpa only [BitVec.add_zero] using h1
  dsimp only at ex6
  rw [if_neg dec6] at ex6
  let m7 := proceed c.base 38 m6
  obtain ⟨edge6,l7⟩ := l6.fall (j:=39) e rfl ex6
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 39 m7) _ (.Regidx 0) (.Regidx 5) 2 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 39 m7) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex7
  let m8 := advanceRegister c.base 39 m7 .x5 (2#64)
  obtain ⟨edge7,l8⟩ := l7.writeReg (j:=40) e .x5 (2#64) rfl (by decide) rfl ex7
  have v16at8 : m8.regs.get? .x16 = some (((a) + 0#64) &&& 7#64) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have v5at8 : m8.regs.get? .x5 = some (2#64) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex8 := branch40 e l8 v16at8 v5at8
  have dec8 : ¬((((a) + 0#64) &&& 7#64) = (2#64)) := by simpa only [BitVec.add_zero] using h2
  dsimp only at ex8
  rw [if_neg dec8] at ex8
  let m9 := proceed c.base 40 m8
  obtain ⟨edge8,l9⟩ := l8.fall (j:=41) e rfl ex8
  have ex9 := Observed.RISCV64.execute_addi (prepared c.base 41 m9) _ (.Regidx 0) (.Regidx 5) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 41 m9) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex9
  let m10 := advanceRegister c.base 41 m9 .x5 (1#64)
  obtain ⟨edge9,l10⟩ := l9.writeReg (j:=42) e .x5 (1#64) rfl (by decide) rfl ex9
  have v16at10 : m10.regs.get? .x16 = some (((a) + 0#64) &&& 7#64) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have v5at10 : m10.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex10 := branch42 e l10 v16at10 v5at10
  have dec10 : ¬((((a) + 0#64) &&& 7#64) = (1#64)) := by simpa only [BitVec.add_zero] using h3
  dsimp only at ex10
  rw [if_neg dec10] at ex10
  let m11 := proceed c.base 42 m10
  obtain ⟨edge10,l11⟩ := l10.fall (j:=43) e rfl ex10
  have ex11 := Observed.RISCV64.execute_addi (prepared c.base 43 m11) _ (.Regidx 0) (.Regidx 5) 5 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 43 m11) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex11
  let m12 := advanceRegister c.base 43 m11 .x5 (5#64)
  obtain ⟨edge11,l12⟩ := l11.writeReg (j:=44) e .x5 (5#64) rfl (by decide) rfl ex11
  have v16at12 : m12.regs.get? .x16 = some (((a) + 0#64) &&& 7#64) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have v5at12 : m12.regs.get? .x5 = some (5#64) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex12 := branch44 e l12 v16at12 v5at12
  have dec12 : ¬((((a) + 0#64) &&& 7#64) ≠ (5#64)) := by exact fun hn => hn (by simpa only [BitVec.add_zero] using h4)
  dsimp only at ex12
  rw [if_neg dec12] at ex12
  let m13 := proceed c.base 44 m12
  obtain ⟨edge12,l13⟩ := l12.fall (j:=45) e rfl ex12
  have v28at13 : m13.regs.get? .x28 = some (word c.q.input.length) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have v13at13 : m13.regs.get? .x13 = some (word n) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex13 := Observed.RISCV64.execute_sub (prepared c.base 45 m13) _ (.Regidx 13) (.Regidx 28) (.Regidx 28) _ _
    (reg28 _ _ ((prepare_read (by decide)).trans v28at13)) (reg13 _ _ ((prepare_read (by decide)).trans v13at13)) (put28 _ _)
  let m14 := advanceRegister c.base 45 m13 .x28 ((word c.q.input.length) - (word n))
  obtain ⟨edge13,l14⟩ := l13.writeReg (j:=46) e .x28 ((word c.q.input.length) - (word n)) rfl (by decide) rfl ex13
  have ex14 := Observed.RISCV64.execute_addi (prepared c.base 46 m14) _ (.Regidx 0) (.Regidx 5) 4 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 46 m14) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex14
  let m15 := advanceRegister c.base 46 m14 .x5 (4#64)
  obtain ⟨edge14,l15⟩ := l14.writeReg (j:=47) e .x5 (4#64) rfl (by decide) rfl ex14
  have v28at15 : m15.regs.get? .x28 = some ((word c.q.input.length) - (word n)) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have v5at15 : m15.regs.get? .x5 = some (4#64) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15]
  have ex15 := branch47 e l15 v28at15 v5at15
  have dec15 : ((word c.q.input.length) - (word n)) < (4#64) := by exact h5
  dsimp only at ex15
  rw [if_pos dec15] at ex15
  let m16 := redirect c.base 47 76 m15
  obtain ⟨edge15,l16⟩ := l15.taken (j:=76) e ex15
  have ex16 := Observed.RISCV64.execute_addi (prepared c.base 76 m16) _ (.Regidx 0) (.Regidx 28) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 76 m16) = .ok 0#64 _ from rfl) (put28 _ _)
  rw [BitVec.zero_add] at ex16
  let m17 := advanceRegister c.base 76 m16 .x28 (18446744073709551615#64)
  obtain ⟨edge16,l17⟩ := l16.writeReg (j:=77) e .x28 (18446744073709551615#64) rfl (by decide) rfl ex16
  let m18 := redirect c.base 77 79 m17
  obtain ⟨edge17,l18⟩ := l17.taken (j:=79) e (jump77 e l17)
  have ex18 := Observed.RISCV64.execute_addi (prepared c.base 79 m18) _ (.Regidx 0) (.Regidx 29) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 79 m18) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex18
  let m19 := advanceRegister c.base 79 m18 .x29 (0#64)
  obtain ⟨edge18,l19⟩ := l18.writeReg (j:=80) e .x29 (0#64) rfl (by decide) rfl ex18
  have ex19 := Observed.RISCV64.execute_addi (prepared c.base 80 m19) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 80 m19) = .ok 0#64 _ from rfl) (put14 _ _)
  rw [BitVec.zero_add] at ex19
  let m20 := advanceRegister c.base 80 m19 .x14 (0#64)
  obtain ⟨edge19,l20⟩ := l19.writeReg (j:=81) e .x14 (0#64) rfl (by decide) rfl ex19
  have ex20 := Observed.RISCV64.execute_addi (prepared c.base 81 m20) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 81 m20) = .ok 0#64 _ from rfl) (put15 _ _)
  rw [BitVec.zero_add] at ex20
  let m21 := advanceRegister c.base 81 m20 .x15 (0#64)
  obtain ⟨edge20,l21⟩ := l20.writeReg (j:=82) e .x15 (0#64) rfl (by decide) rfl ex20
  have ex21 := Observed.RISCV64.execute_addi (prepared c.base 82 m21) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 82 m21) = .ok 0#64 _ from rfl) (put13 _ _)
  rw [BitVec.zero_add] at ex21
  let m22 := advanceRegister c.base 82 m21 .x13 (0#64)
  obtain ⟨edge21,l22⟩ := l21.writeReg (j:=83) e .x13 (0#64) rfl (by decide) rfl ex21
  refine ⟨m22,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (edge6.recorded rfl (edge7.recorded rfl (edge8.recorded rfl (edge9.recorded rfl (edge10.recorded rfl (edge11.recorded rfl (edge12.recorded rfl (edge13.recorded rfl (edge14.recorded rfl (edge15.recorded rfl (edge16.recorded rfl (edge17.recorded rfl (edge18.recorded rfl (edge19.recorded rfl (edge20.recorded rfl (edge21.recorded rfl (.done _))))))))))))))))))))))
  refine ⟨l22,?_,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,old15,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,nextIndex n]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.CtlIdontwant.RISCV64
