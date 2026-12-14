import Proofs.AppStreamRISCV64Fields

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine executeScalar)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 write_x1 write_x5)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]
variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 23}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem epilogue {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 20)
    (stored : mappedBytes (p.view t) (c.slot 24) 8 = c.caller)
    (zero : t.regs.get? .x10 = some 0#64) :
    ∃ final, Prefix c p (c.live p s) [20,21,22] t final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = t.mem := by
  let a := advanceRegister c.base 20 t .x1 c.caller
  let d := advanceRegister c.base 21 a .x2 c.stack
  let final := returns c.base c.caller d
  obtain ⟨one, next⟩ := active.load (slot := c.live p s) b (r 2) (r 1) .x1 id 24 c.frameBase (c.slot 24) c.caller rfl
    (fun m regs => read_x2 m _ (by rw [regs, prepare_read (by decide)]; exact active.stack))
    (.inr (.inl (slotWord c 3))) rfl (aligned_offset _ 24 (frame_aligned b.stackAligned) (by decide))
    stored ⟨c.wholeFrame, by simp [Call.loans], b.frameSpan (slotWord c 3)⟩
    write_x1 (by decide) (by decide) rfl
    (by simp only [observed, wrapperEvent, active.stack, Option.map_some]; rfl) (j := 21) rfl
  have restored : c.frameBase + 32#64 = c.stack := by
    exact BitVec.sub_add_cancel c.stack 32
  have two := b.closeRegister (slot := c.live p s) next.stable next.loaded 21 next.pc .x2 c.stack rfl
    (fun u regs _ ready => by
      have ran := stack_leave ready (by rw [regs]; exact next.stack)
      change fetchedStep c.base 21 u (advanceRegister c.base 21 u .x2 (c.frameBase + 32#64)) at ran
      rwa [restored] at ran)
  have stableD := advance_stable next.stable c.base 21 .x2 c.stack rfl
  have prep := stableD.put .nextPC (sequential c.base 22) rfl
  have dPC : d.regs.get? .PC = some (sitePC c.base 22) :=
    (read_put _ _ _).trans (congrArg some (pc_next c.base 21 22 rfl))
  have aLink : a.regs.get? .x1 = some c.caller := advance_known c.base 20 t .x1 c.caller (by decide)
  have link : d.regs.get? .x1 = some c.caller :=
    (advance_other c.base 21 a .x2 .x1 c.stack (by decide) (by decide) (by decide)).trans aLink
  have dStack : d.regs.get? .x2 = some c.stack := advance_known c.base 21 a .x2 c.stack (by decide)
  have dZero : d.regs.get? .x10 = some 0#64 :=
    (advance_other c.base 21 a .x2 .x10 c.stack (by decide) (by decide) (by decide)).trans
      ((advance_other c.base 20 t .x1 .x10 c.caller (by decide) (by decide) (by decide)).trans zero)
  have three : ClosedStep c p (c.live p s) 22 d final := by
    refine ⟨rfl, ?_⟩
    intro writes safe
    have loadedD : Loaded c p d := active.loaded.memory rfl
    obtain ⟨stable, _, ready⟩ := b.peerReady stableD loadedD 22 dPC writes safe
    have fromLink : (applyPeerWrites d writes).regs.get? .x1 = some c.caller := by
      simpa only [applyPeerWrites_regs] using link
    have profile := b.profile _ (stable.put .nextPC (sequential c.base 22) rfl)
    have ran := return_to_caller ready fromLink b.callerTarget profile.1 profile.2.1
    have commute : returns c.base c.caller (applyPeerWrites d writes) = applyPeerWrites final writes := by
      simp only [final, returns, prepare_peers, put_peers]
    rw [← commute]
    exact ran
  refine ⟨final, .cons one (.cons two (.cons three (.nil _))),
    (prep.put .nextPC c.caller rfl).put .PC c.caller rfl, read_put _ _ _, ?_, ?_, ?_, rfl⟩
  · change final.regs.get? .x1 = _
    simpa (disch := decide) only [final, returns, prepare, read_put_other] using link
  · change final.regs.get? .x2 = _
    simpa (disch := decide) only [final, returns, prepare, read_put_other] using dStack
  · change final.regs.get? .x10 = _
    simpa (disch := decide) only [final, returns, prepare, read_put_other] using dZero

end Libp2p.AppStream.RISCV64
