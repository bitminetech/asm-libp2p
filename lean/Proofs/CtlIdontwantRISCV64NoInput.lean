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

theorem simNoInput {n : Nat} (e : Boundary c p s) (_h : Fits c.q n)
    (inv : Inv prev z c p s t n .initial) (h0 : c.q.input.length = 0) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.noInput,n⟩) u ∧ Inv prev z c p s u n (.report empty) := by
  have l0 : Live c p s t 14 := inv.live
  obtain ⟨old13,old28,old29⟩ := inv.regs
  have := e.valid.count
  have same : word c.q.input.length = 0#64 ↔ c.q.input.length = 0 := by
    rw [← BitVec.toNat_inj]
    simp [word,Nat.mod_eq_of_lt (show c.q.input.length < 2^64 by omega)]
  have v28at0 : t.regs.get? .x28 = some (word c.q.input.length) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29]
  have ex0 := branch14 e l0 v28at0
  have dec0 : (word c.q.input.length) = (0#64) := by exact same.mpr h0
  dsimp only at ex0
  rw [if_pos dec0] at ex0
  let m1 := redirect c.base 14 78 t
  obtain ⟨edge0,l1⟩ := l0.taken (j:=78) e ex0
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 78 m1) _ (.Regidx 0) (.Regidx 28) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 78 m1) = .ok 0#64 _ from rfl) (put28 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 78 m1 .x28 (0#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=79) e .x28 (0#64) rfl (by decide) rfl ex1
  have ex2 := Observed.RISCV64.execute_addi (prepared c.base 79 m2) _ (.Regidx 0) (.Regidx 29) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 79 m2) = .ok 0#64 _ from rfl) (put29 _ _)
  rw [BitVec.zero_add] at ex2
  let m3 := advanceRegister c.base 79 m2 .x29 (0#64)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=80) e .x29 (0#64) rfl (by decide) rfl ex2
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 80 m3) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 80 m3) = .ok 0#64 _ from rfl) (put14 _ _)
  rw [BitVec.zero_add] at ex3
  let m4 := advanceRegister c.base 80 m3 .x14 (0#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=81) e .x14 (0#64) rfl (by decide) rfl ex3
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 81 m4) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 81 m4) = .ok 0#64 _ from rfl) (put15 _ _)
  rw [BitVec.zero_add] at ex4
  let m5 := advanceRegister c.base 81 m4 .x15 (0#64)
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=82) e .x15 (0#64) rfl (by decide) rfl ex4
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 82 m5) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 82 m5) = .ok 0#64 _ from rfl) (put13 _ _)
  rw [BitVec.zero_add] at ex5
  let m6 := advanceRegister c.base 82 m5 .x13 (0#64)
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=83) e .x13 (0#64) rfl (by decide) rfl ex5
  refine ⟨m6,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (.done _))))))
  refine ⟨l6,?_,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,nextIndex n]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.CtlIdontwant.RISCV64
