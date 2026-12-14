import Proofs.FanoutClearTopicRISCV64Write

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open VarintLength.RISCV64 (applyPeerWrites)
open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (aligned_offset)

structure Advanced (c : Call) (p : Mapping) (s t u : Machine) (n : Nat) : Prop where
  run : ClosedRun c p ([29,30].map (wrapperEvent c n)) t u
  stable : Stable p s u
  loaded : Loaded c p u
  pc : u.regs.get? .PC = some (sitePC c.base 11)
  index : u.regs.get? .x19 = some (BitVec.ofNat 64 (n + 1))
  memory : u.mem = t.mem
  registers : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x19 → u.regs.get? r = t.regs.get? r

theorem advanceIndex {c : Call} {p : Mapping} {s t : Machine} {n : Nat}
    (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 29))
    (index : t.regs.get? .x19 = some (BitVec.ofNat 64 n)) :
    ∃ u, Advanced c p s t u n := by
  let word := BitVec.ofNat 64 (n + 1)
  let a := advanceRegister c.base 29 t .x19 word
  have add : (QEvent.RISCV64.executeScalar (siteAt 29).scalar).run (prepare c.base 29 t) =
      .ok (.Retire_Success ()) (put (prepare c.base 29 t) .x19 word) := by
    let m := prepare c.base 29 t
    have read := readX19 m _ ((prepareRead (by decide)).trans index)
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 19) (.Regidx 19) 1
      (BitVec.ofNat 64 n) read ?_
    change (wX_bits (.Regidx 19) (BitVec.ofNat 64 n + BitVec.ofNat 64 1)).run m = _
    rw [← BitVec.ofNat_add]
    rfl
  have r29 : ClosedStep c p t a (wrapperEvent c n 29) :=
    e.closedWriteRegister stable loaded 29 pc .x19 word (by decide) add
  have sa : Stable p s a := advance_stable stable c.base 29 .x19 word rfl
  have la : Loaded c p a := loaded.memory rfl
  have pc30 := advancePc c.base 29 30 t .x19 word rfl
  let m := prepare c.base 30 a
  let j := put m .nextPC (sitePC c.base 11)
  let u := put j .PC (sitePC c.base 11)
  have sm : Stable p s m := sa.put .nextPC _ rfl
  have jumpTarget : sitePC c.base 30 + sign_extend (m := 64) (-60#21) = sitePC c.base 11 := by
    change c.base + 86#64 + (-60#64) = c.base + 26#64
    rw [BitVec.add_assoc]
    rfl
  have even : Sail.BitVec.access (sitePC c.base 30 + sign_extend (m := 64) (-60#21)) 0 = 0#1 := by
    rw [jumpTarget]
    exact aligned_offset c.base e.textEven 26 (by decide)
  have jump : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt 30).scalar).run (applyPeerWrites m writes) = .ok (.Retire_Success ()) (applyPeerWrites (j) writes) := by
    intro writes safe
    have profW := e.profile _ (sm.trans (Stable.peers m writes (fun w hw => (safe w hw).1)))
    have sem := Decay.RISCV64.execute_unlinked_jump (applyPeerWrites m writes) (sitePC c.base 30) (sequential c.base 30) (-60#21)
      (by rw [applyPeerWrites_regs]; exact (prepareRead (by decide)).trans pc30)
      (by rw [applyPeerWrites_regs]; exact read_put _ _ _) even profW.compressed
    rw [jumpTarget,peerPut] at sem
    exact sem
  have r30 : ClosedStep c p a u (wrapperEvent c n 30) :=
    e.closedRetire sa la 30 pc30 jump _ (read_put _ _ _)
  have prior (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) : u.regs.get? r = a.regs.get? r := by
    unfold u j
    rw [read_put_other _ _ _ _ hpc, read_put_other _ _ _ _ hn]
    exact prepareRead hn
  refine ⟨u,⟨.next r29 (.next r30 (.done _)),(sm.put .nextPC _ rfl).put .PC _ rfl,
    la.memory rfl, read_put _ _ _, ?_,rfl,?_⟩⟩
  · exact (prior _ (by decide) (by decide)).trans (advanceKnown _ _ _ _ _ (by decide))
  · intro r hpc hn hi
    exact (prior r hpc hn).trans (advanceRegOther _ _ _ _ _ hpc hn hi)

end Libp2p.FanoutClearTopic.RISCV64
