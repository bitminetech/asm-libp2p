import Proofs.StreamResetRISCV64Trailer
noncomputable section
namespace Libp2p.StreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 550000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem exitLoop (e : Boundary c p s) (d : ReadyAt c p s t []) :
    ∃ u, Segment c.base c.caller t (exitPath c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = (finishState (storeWord p) c.state c.q t).mem ∧ Footprint c p s u := by
  obtain ⟨x,tested,l18,sp0,reg,last,m0⟩ := empty e d
  have ah : AtHead c.q c.state [] (loadWord p x) := by rw [sameRead p m0];exact d.atHead
  obtain ⟨v,tail,l13,sp,mv⟩ := trailer e l18 reg last sp0 ah
  have mem := mv.trans (finishCongr p c.state c.q m0)
  let first := storeWord p t (c.record+96) (-1)
  let second := storeWord p first (c.record+104) 0
  have foot := footprintStep e (footprintStep e (footprintStep e d.outside
    (fieldWrite e 96 rfl (by decide)) (-1)) (fieldWrite e 104 rfl (by decide)) 0)
    (fieldWrite e 24 rfl (by decide)) (resetFlags c.q.flags)
  let w := advanceRegister c.base 24 v .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 24 v) _ (.Regidx 0) (.Regidx 10)
    0#12 0#64 (by rfl) (put10 _ _)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=25) e .x10 0#64 rfl (by decide) rfl ex
  have edge13 : Recorded c (event c.base 24) v w := h13.recorded rfl
  have link : loadWord p w c.frame = c.caller := by
    rw [sameRead p (show w.mem = (finishState (storeWord p) c.state c.q t).mem from mem)]
    exact (keepLink e second 24 rfl (by decide) (resetFlags c.q.flags)).trans
      ((keepLink e first 104 rfl (by decide) 0).trans ((keepLink e t 96 rfl (by decide) (-1)).trans d.link))
  have stack : w.regs.get? .x2 = some c.frame :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  obtain ⟨u,last,st,pc,stack,ra,zero,m⟩ := finish e l14 stack (advance_known _ _ _ _ _ (by decide)) link
  refine ⟨u,tested.append (tail.append (edge13 last)),st,pc,stack,ra,zero,m.trans mem,?_⟩
  intro a out
  rw [m.trans mem]
  exact foot _ out

end Libp2p.StreamReset.RISCV64
