import Proofs.QResetRISCV64Finish

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open ConnHandle.RISCV64 (write_x1)
open VarintLength.RISCV64 (applyPeerWrites put_peers)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem finish_return {c : Call} {p : Mapping} {s t : Machine} (b : Entry c p s)
    (a : Active c p s t 18) (value : t.regs.get? .x10 = some (status c.request))
    (mem : t.mem = (result c p s).mem) :
    ∃ u, Closed c p ([18,19,20].map (wrapperEvent c)) t u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.returnPC ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.returnPC ∧ u.regs.get? .x10 = some (status c.request) ∧
      u.mem = (result c p s).mem := by
  let t1 := advanceRegister c.base 18 t .x1 c.returnPC
  obtain ⟨ran18, a19⟩ := a.loadSlot b 40 (r 1) .x1 id 40 c.returnPC rfl rfl
    (by decide) (by decide) ⟨5, rfl⟩ ((Snapshot.congr mem).trans (final_link_word b))
    write_x1 (by decide) (by decide) rfl rfl rfl (j := 19) rfl
  let t2 := advanceRegister c.base 19 t1 .x2 c.stack
  have balance : c.frameBase + 48#64 = c.stack := BitVec.sub_add_cancel _ _
  have ran19 := b.closeRegister a19.stable a19.loaded 19 a19.pc .x2 c.stack rfl
    (fun u regs _ ready => by
      apply ready.write_register .x2 c.stack (by decide)
      have r : (prepare c.base 19 u).regs.get? .x2 = some c.frameBase := by
        rw [prepare_read (by decide), regs]
        exact a19.stack
      rw [← balance]
      exact MplexHeader.RISCV64.execute_stack_adjust (prepare c.base 19 u) c.frameBase 48 r)
  have st2 := advance_stable a19.stable c.base 19 .x2 c.stack rfl
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 20) :=
    (read_put _ _ _).trans (congrArg some (pc_next _ 19 20 rfl))
  have sp2 : t2.regs.get? .x2 = some c.stack := advance_known _ _ _ _ _ (by decide)
  have link2 : t2.regs.get? .x1 = some c.returnPC :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_known _ _ _ _ _ (by decide))
  have status2 : t2.regs.get? .x10 = some (status c.request) :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans value)
  let u := returns c.base c.returnPC t2
  have ran20 : Closed c p [wrapperEvent c 20] t2 u := by
    apply Closed.next _ (.done _)
    intro writes allowed
    obtain ⟨stable, _, ready⟩ := b.peerReady st2 (a19.loaded.memory (s := t1) (t := t2) rfl) 20 pc2 writes allowed
    let start := prepare c.base 20 (applyPeerWrites t2 writes)
    have atNext : start.regs.get? .nextPC = some (sequential c.base 20) := read_put _ _ _
    have lk : start.regs.get? .x1 = some c.returnPC :=
      (prepare_read (by decide)).trans ((congrArg (·.get? .x1) (VarintLength.RISCV64.applyPeerWrites_regs _ _)).trans link2)
    have grants := b.profile start (stable.put .nextPC _ rfl)
    have effect := MplexHeader.RISCV64.execute_saved_return start c.returnPC _ lk atNext b.returnEven
      grants.compressed grants.noLandingPads
    have fetched := ready.retire effect c.returnPC (read_put _ _ _)
    have commutes : returns c.base c.returnPC (applyPeerWrites t2 writes) = applyPeerWrites u writes := by
      simp only [u, returns, prepare_peers, put_peers]
    exact Step.wrapper 20 (commutes ▸ fetched)
  have closedPrefix : Closed c p ([18,19].map (wrapperEvent c)) t t2 :=
    (Prefix.cons ran18 (.cons ran19 (.nil _))).closed
  have preserve (reg : Register) (npc : reg ≠ .nextPC) (pc : reg ≠ .PC) :
      u.regs.get? reg = t2.regs.get? reg := by
    change (put (put (prepare c.base 20 t2) .nextPC c.returnPC) .PC c.returnPC).regs.get? reg = _
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ npc]
    exact prepare_read npc
  exact ⟨u, closedPrefix.append ran20,
    ((st2.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl,
    read_put _ _ _, (preserve _ (by decide) (by decide)).trans sp2,
    (preserve _ (by decide) (by decide)).trans link2, (preserve _ (by decide) (by decide)).trans status2, mem⟩

theorem execute_reset {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    ∃ u, Closed c p (trace c) s u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.returnPC ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.returnPC ∧ u.regs.get? .x10 = some (status c.request) ∧
      u.mem = (result c p s).mem := by
  obtain ⟨t, pre, stable, pc, value, sp, mem⟩ := reserve b
  have active : Active c p s t 12 := ⟨stable, (reserved_loaded b).memory mem, pc, sp⟩
  obtain ⟨ran, branched, status, kept⟩ := branch b active value
  have memAtBranch := kept.trans mem
  by_cases fits : c.request.fits
  · have suc : Active c p s (afterBranch c t) 13 := by simpa only [if_pos fits] using branched
    obtain ⟨after, steps, onwards, value', memory⟩ := success_steps b suc status memAtBranch fits
    obtain ⟨u, done, result⟩ := finish_return b onwards value' memory
    have joined := pre.append (ran.append (steps.closed.append done))
    refine ⟨u, ?_, result⟩
    simpa only [trace, suffixTrace, if_pos fits, List.map_append, List.append_assoc] using joined
  · have fail : Active c p s (afterBranch c t) 18 := by simpa only [if_neg fits] using branched
    obtain ⟨u, done, result⟩ := finish_return b fail status (memAtBranch.trans (no_result b fits))
    have joined := pre.append (ran.append done)
    refine ⟨u, ?_, result⟩
    simpa only [trace, suffixTrace, if_neg fits, List.nil_append, List.map_append, List.append_assoc] using joined

end Libp2p.QReset.RISCV64
