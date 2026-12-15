import Proofs.FreeKeptRISCV64Finish
noncomputable section
namespace Libp2p.FreeKept.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem exitLoop (e : Boundary c p s) (d : ReadyAt c p s t []) :
    ∃ u, Segment c.base c.caller t (exitPath c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  obtain ⟨v,tested,l13,sp,mem⟩ := empty e d
  let w := advanceRegister c.base 13 v .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 13 v) _ (.Regidx 0) (.Regidx 10)
    0#12 0#64 (by rfl) (put10 _ _)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x10 0#64 rfl (by decide) rfl ex
  have edge13 : Recorded c (event c.base 13) v w := h13.recorded rfl
  have link : loadWord p w c.frame = c.caller := by
    rw [sameRead p (show w.mem = t.mem from mem)]; exact d.link
  have stack : w.regs.get? .x2 = some c.frame :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  obtain ⟨u,last,st,pc,stack,ra,zero,m⟩ := finish e l14 stack (advance_known _ _ _ _ _ (by decide)) link
  exact ⟨u,tested.append (edge13 last),st,pc,stack,ra,zero,m.trans mem⟩

end Libp2p.FreeKept.RISCV64
