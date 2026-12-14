import Proofs.OnAppScoreRISCV64Hit

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

open ConnHandle.RISCV64 (read_x2 write_x1)
open VarintLength.RISCV64 (put_peers)

omit peerPlacement in
def returns (base caller : Address) (s : Machine) : Machine :=
  put (put (prepare base 16 s) .nextPC caller) .PC caller

theorem epilogue {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (active : Active c p s t 14)
    (stored : mappedBytes (p.view t) (c.frame + 24#64) 8 = c.caller)
    (zero : t.regs.get? .x10 = some 0#64) :
    ∃ final, Prefix c p s [14,15,16] t final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.sp ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = t.mem := by
  let a := advanceRegister c.base 14 t .x1 c.caller
  let d := advanceRegister c.base 15 a .x2 c.sp
  let final := returns c.base c.caller d
  obtain ⟨one, next⟩ := active.load b (r 2) (r 1) .x1 id 24 c.frame (c.frame + 24#64) c.caller rfl
    (fun m regs => read_x2 m _ (by rw [regs, prepare_read (by decide)]; exact active.stack))
    (.inl (frame_word c 3)) rfl (aligned_word b.stackAligned (frame_word c 3))
    stored
    write_x1 (by decide) (by decide) rfl
    (by simp only [observed, wrapperEvent, active.stack, Option.map_some]) (j := 15) rfl
  have restored : c.frame + 32#64 = c.sp := by
    change c.sp - 32#64 + 32#64 = c.sp
    exact BitVec.sub_add_cancel _ _
  have two := b.closeRegister next.stable next.loaded 15 next.pc .x2 c.sp rfl
    (fun u regs _ ready => by
      have ran := stack_leave ready (by rw [regs]; exact next.stack)
      change fetchedStep c.base 15 u (advanceRegister c.base 15 u .x2 (c.frame + 32#64)) at ran
      rwa [restored] at ran)
  have stableD := advance_stable next.stable c.base 15 .x2 c.sp rfl
  have prep := stableD.put .nextPC (sequential c.base 16) rfl
  have dPC : d.regs.get? .PC = some (sitePC c.base 16) :=
    (read_put _ _ _).trans (congrArg some (pc_next c.base 15 16 rfl))
  have aLink : a.regs.get? .x1 = some c.caller := advance_known c.base 14 t .x1 c.caller (by decide)
  have link : d.regs.get? .x1 = some c.caller :=
    (advance_other c.base 15 a .x2 .x1 c.sp (by decide) (by decide) (by decide)).trans aLink
  have dStack : d.regs.get? .x2 = some c.sp := advance_known c.base 15 a .x2 c.sp (by decide)
  have dZero : d.regs.get? .x10 = some 0#64 :=
    (advance_other c.base 15 a .x2 .x10 c.sp (by decide) (by decide) (by decide)).trans
      ((advance_other c.base 14 t .x1 .x10 c.caller (by decide) (by decide) (by decide)).trans zero)
  have three : ClosedStep c p s 16 d final := by
    refine ⟨rfl, ?_⟩
    intro writes safe
    have loadedD : Loaded c p d := active.loaded.memory rfl
    obtain ⟨stable, _, ready⟩ := b.peerReady stableD loadedD 16 dPC writes safe
    have fromLink : (applyPeerWrites d writes).regs.get? .x1 = some c.caller := by
      simpa only [applyPeerWrites_regs] using link
    have profile := b.profile _ (stable.put .nextPC (sequential c.base 16) rfl)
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

end Libp2p.OnAppScore.RISCV64
