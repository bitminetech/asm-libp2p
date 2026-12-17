import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlIdontwantRISCV64Flow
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
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 120}

variable {m : Machine} {o : Response} {left head : Word}
open VarintLength.RISCV64 (patchByte)
theorem returnZero (e : Boundary c p s)
    (h : ExitAt c p s t m)
    (_z : Ready (storage c p s) c.q m left head) :
    ∃ u, Segment c.base c.caller t (phase c exitPath) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = m.mem := by
  obtain ⟨l0,mem⟩ := h
  have ex0 := Observed.RISCV64.execute_addi (prepared c.base 118 t) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 118 t) = .ok 0#64 _ from rfl) (put10 _ _)
  rw [BitVec.zero_add] at ex0
  let m1 := advanceRegister c.base 118 t .x10 (0#64)
  obtain ⟨edge0,l1⟩ := l0.writeReg (j:=119) e .x10 (0#64) rfl (by decide) rfl ex0
  have link := (l1.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 119 m1) := l1.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 119 m1) c.caller (sequentialTarget c.base 119)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let m2 := returns c.base c.caller m1
  have edge1 : Edge c 119 m1 m2 := l1.step e ret (read_put _ _ _)
  refine ⟨m2,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (.done _))
  refine ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,mem⟩
  exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)).trans
    ((read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans
    ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))


end Libp2p.CtlIdontwant.RISCV64
