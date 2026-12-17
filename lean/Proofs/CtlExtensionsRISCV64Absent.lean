import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlExtensionsRISCV64Selection
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlExtensions.RISCV64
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
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 95}

theorem simAbsent {n : Nat} {o : Response} {prev : Word} (e : Boundary c p s)
    (inv : Inv prev c p s t n (.report o)) (d0 : o.found ≠ 1) :
    ∃ u, Segment c.base c.caller t (decisionTrace c .absent) u ∧ After c p s u o prev (none) := by
  have l0 : Live c p s t 78 := inv.live
  obtain ⟨old28,old29,old14,old15,old13⟩ := inv.regs
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 78 t) _ (.Regidx 0) (.Regidx 5) 1 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 78 t) = .ok 0#64 _ from rfl) (put5 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 78 t .x5 (1#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=79) e .x5 (1#64) rfl (by decide) rfl ex0
  have v28at1 : m1.regs.get? .x28 = some (o.found) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old28,old29,old14,old15,old13]
  have v5at1 : m1.regs.get? .x5 = some (1#64) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old28,old29,old14,old15,old13]
  have ex1 := branch79 e l1 v28at1 v5at1
  have dec1 : (o.found) ≠ (1#64) := by exact d0
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 79 86 m1
  obtain ⟨edge1,l2⟩ := l1.taken (j:=86) e ex1
  refine ⟨m2,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (.done _))
  simp only [After]
  refine ⟨l2,?_,?_,?_⟩
  · exact inv.mem
  all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,inv.src,inv.io,inv.lastVal,old28,old29,old14,old15,old13,atStage,source,word,BitVec.ofNat_toNat,BitVec.add_zero]
  all_goals repeat' first | exact True.intro | apply And.intro | rfl

end Libp2p.CtlExtensions.RISCV64
