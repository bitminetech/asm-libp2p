import Proofs.FanoutClearTopicRISCV64Restore

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open VarintLength.RISCV64 (applyPeerWrites)
open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x2)

set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

theorem setStatus {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (pc : t.regs.get? .PC = some (sitePC c.base 31)) :
    let u := advanceRegister c.base 31 t .x10 0
    ClosedStep c p t u (wrapperEvent c 0 31) ∧ Stable p s u ∧ Loaded c p u ∧
    u.regs.get? .PC = some (sitePC c.base 32) := by
  let m := prepare c.base 31 t
  have sem : (QEvent.RISCV64.executeScalar (siteAt 31).scalar).run m =
      .ok (.Retire_Success ()) (put m .x10 0) := by
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 0 0 rfl rfl
  exact ⟨e.closedWriteRegister stable loaded 31 pc .x10 0 (by decide) sem,
    advance_stable stable c.base 31 .x10 0 rfl, loaded.memory rfl, advancePc c.base 31 32 t .x10 0 rfl⟩

structure ReturnedToCaller (c : Call) (p : Mapping) (s t u : Machine) : Prop where
  run : ClosedRun c p ([37,38].map (wrapperEvent c 0)) t u
  stable : Stable p s u
  loaded : Loaded c p u
  pc : u.regs.get? .PC = some c.returnPC
  stack : u.regs.get? .x2 = some c.stack
  memory : u.mem = t.mem
  registers : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x2 → u.regs.get? r = t.regs.get? r

theorem returnToCaller {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t) (pc : t.regs.get? .PC = some (sitePC c.base 37))
    (stack : t.regs.get? .x2 = some c.frameBase) (link : t.regs.get? .x1 = some c.returnPC) :
    ∃ u, ReturnedToCaller c p s t u := by
  let a := advanceRegister c.base 37 t .x2 c.stack
  have addBack : c.frameBase + (64#12).signExtend 64 = c.stack := by
    change c.stack - 64#64 + 64#64 = c.stack
    exact BitVec.sub_add_cancel _ _
  have add : (QEvent.RISCV64.executeScalar (siteAt 37).scalar).run (prepare c.base 37 t) =
      .ok (.Retire_Success ()) (put (prepare c.base 37 t) .x2 c.stack) := by
    let m := prepare c.base 37 t
    have read := read_x2 m _ ((prepareRead (by decide)).trans stack)
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 64 c.frameBase read ?_
    change (wX_bits (.Regidx 2) (c.frameBase + (64#12).signExtend 64)).run m = _
    rw [addBack]
    rfl
  have r37 : ClosedStep c p t a (wrapperEvent c 0 37) :=
    e.closedWriteRegister stable loaded 37 pc .x2 c.stack (by decide) add
  have sa : Stable p s a := advance_stable stable c.base 37 .x2 c.stack rfl
  have la : Loaded c p a := loaded.memory rfl
  have pa := advancePc c.base 37 38 t .x2 c.stack rfl
  let m := prepare c.base 38 a
  let j := put m .nextPC c.returnPC
  let u := put j .PC c.returnPC
  have sm : Stable p s m := sa.put .nextPC _ rfl
  have linkM : m.regs.get? .x1 = some c.returnPC :=
    (prepareRead (by decide)).trans
      ((advanceRegOther _ _ _ _ _ (by decide) (by decide) (by decide)).trans link)
  have ret : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt 38).scalar).run (applyPeerWrites m writes) = .ok (.Retire_Success ()) (applyPeerWrites (j) writes) := by
    intro writes safe
    have profW := e.profile _ (sm.trans (Stable.peers m writes (fun w hw => (safe w hw).1)))
    unfold j
    rw [← peerPut]
    exact Decay.RISCV64.execute_return _ c.returnPC (sequential c.base 38)
      (by rw [applyPeerWrites_regs,linkM]) (by rw [applyPeerWrites_regs]; exact read_put _ _ _)
      e.returnEven profW.compressed profW.noLandingPads
  have r38 : ClosedStep c p a u (wrapperEvent c 0 38) :=
    e.closedRetire sa la 38 pa ret _ (read_put _ _ _)
  have unchanged (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) : u.regs.get? r = a.regs.get? r := by
    unfold u j
    rw [read_put_other _ _ _ _ hpc, read_put_other _ _ _ _ hn]
    exact prepareRead hn
  refine ⟨u,⟨.next r37 (.next r38 (.done _)),(sm.put .nextPC _ rfl).put .PC _ rfl,
    la.memory rfl,read_put _ _ _,?_,rfl,?_⟩⟩
  · exact (unchanged _ (by decide) (by decide)).trans (advanceKnown _ _ _ _ _ (by decide))
  · intro r hpc hn hsp
    exact (unchanged r hpc hn).trans (advanceRegOther _ _ _ _ _ hpc hn hsp)

end Libp2p.FanoutClearTopic.RISCV64
