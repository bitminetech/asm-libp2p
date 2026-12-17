import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.FieldBytesRISCV64Selection
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.FieldBytes.RISCV64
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

variable {i j : Fin 92}

theorem simAbsent {n : Nat} {o : Response} (e : Boundary c p s)
    (inv : Inv c p s t n (.report o)) (d0 : o.found ≠ 1) :
    ∃ u, Segment c.base c.caller t (decisionTrace c .absent) u ∧ After c p s u o (some noneFound) := by
  have l0 : Live c p s t 74 := inv.live
  obtain ⟨old28,old29,old14,old15,old13⟩ := inv.regs
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 74 t) _ (.Regidx 0) (.Regidx 5) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 74 t) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 74 t .x5 (1#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=75) e .x5 (1#64) rfl (by decide) rfl ex0
  have v28at1 : m1.regs.get? .x28 = some (o.found) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have v5at1 : m1.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13]
  have ex1 := branch75 e l1 v28at1 v5at1
  have dec1 : (o.found) ≠ (1#64) := by exact d0
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 75 86 m1
  obtain ⟨edge1,l2⟩ := l1.taken (j:=86) e ex1
  have ex2 := Observed.RISCV64.execute_addi (prepared c.base 86 m2) _ (.Regidx 0) (.Regidx 14) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 86 m2) = .ok 0#64 _ from rfl) (put14 _ _)
  rw [BitVec.zero_add] at ex2
  let m3 := advanceRegister c.base 86 m2 .x14 (0#64)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=87) e .x14 (0#64) rfl (by decide) rfl ex2
  have ex3 := Observed.RISCV64.execute_addi (prepared c.base 87 m3) _ (.Regidx 0) (.Regidx 15) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 87 m3) = .ok 0#64 _ from rfl) (put15 _ _)
  rw [BitVec.zero_add] at ex3
  let m4 := advanceRegister c.base 87 m3 .x15 (0#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=88) e .x15 (0#64) rfl (by decide) rfl ex3
  refine ⟨m4,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (.done _))))
  simp only [After]
  refine ⟨l4,?_,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,old28,old29,old14,old15,old13,atStage,source,scalarResult,empty,invalid,BitVec.add_zero,BitVec.zero_add,addByte,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,noneFound,word,BitVec.ofNat_toNat]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.FieldBytes.RISCV64
