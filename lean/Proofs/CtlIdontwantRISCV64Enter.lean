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

theorem simEnter {n : Nat} (e : Boundary c p s) (_h : Fits c.q n)
    (inv : Inv prev z c p s t n .initial) (h0 : c.q.input.length ≠ 0) :
    ∃ u, Segment c.base c.caller t (blockTrace c ⟨.enter,n⟩) u ∧ Inv prev z c p s u n (.scan 0 0 0) := by
  have l0 : Live c p s t 14 := inv.live
  obtain ⟨old13,old28,old29⟩ := inv.regs
  have := e.valid.count
  have same : word c.q.input.length = 0#64 ↔ c.q.input.length = 0 := by
    rw [← BitVec.toNat_inj]
    simp [word,Nat.mod_eq_of_lt (show c.q.input.length < 2^64 by omega)]
  have v28at0 : t.regs.get? .x28 = some (word c.q.input.length) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29]
  have ex0 := branch14 e l0 v28at0
  have dec0 : ¬((word c.q.input.length) = (0#64)) := by exact mt same.mp h0
  dsimp only at ex0
  rw [if_neg dec0] at ex0
  let m1 := proceed c.base 14 t
  obtain ⟨edge0,l1⟩ := l0.fall (j:=15) e rfl ex0
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 15 m1) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 15 m1) = .ok 0#64 _ from rfl) (put14 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 15 m1 .x14 (0#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=16) e .x14 (0#64) rfl (by decide) rfl ex1
  have ex2 := Observed.RISCV64.execute_addi (prepared c.base 16 m2) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 16 m2) = .ok 0#64 _ from rfl) (put15 _ _)
  rw [BitVec.zero_add] at ex2
  let m3 := advanceRegister c.base 16 m2 .x15 (0#64)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=17) e .x15 (0#64) rfl (by decide) rfl ex2
  refine ⟨m3,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (.done _)))
  refine ⟨l3,?_,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old13,old28,old29,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,nextIndex n]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.CtlIdontwant.RISCV64
