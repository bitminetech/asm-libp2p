import Proofs.GossipInReadyRISCV64Control

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open VarintLength.RISCV64 (applyPeerWrites)
open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (aligned_offset patchWord)

set_option maxRecDepth 15000
set_option maxHeartbeats 2200000

def streamJump (c : Call) (s : Machine) : Machine :=
  put (put (put (prepare c.base 5 s) .nextPC (streamEntry c.base)) .x1 (streamResume c.base)) .PC (streamEntry c.base)

theorem jumpToStream {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 5)) :
    ClosedStep c p t (streamJump c t) (wrapperEvent c 5) ∧ Stable p s (streamJump c t) ∧
      Loaded c p (streamJump c t) := by
  let m := prepare c.base 5 t
  have ret : sequential c.base 5 = streamResume c.base := by
    change c.base + 10#64 + 4#64 = c.base + 14#64
    rw [BitVec.add_assoc]
    rfl
  have preStable : Stable p s m := stable.put .nextPC _ rfl
  have link : m.regs.get? .nextPC = some (streamResume c.base) :=
    (read_put t .nextPC (sequential c.base 5)).trans (congrArg some ret)
  have effect : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt 5).scalar).run (applyPeerWrites m writes) =
      .ok (.Retire_Success ()) (applyPeerWrites ((put (put m .nextPC (streamEntry c.base)) .x1 (streamResume c.base))) writes) := by
    intro writes safe
    have profW := e.profile _ (preStable.trans (Stable.peers m writes (fun w hw => (safe w hw).1)))
    change (execute_JAL (-19114#21) (.Regidx 1)).run (applyPeerWrites m writes) = _
    have target : sitePC c.base 5 + (-19114#21).signExtend 64 = streamEntry c.base := stream_target _
    have aligned : Sail.BitVec.access (sitePC c.base 5 + (-19114#21).signExtend 64) 0 = 0#1 :=
      target.symm ▸ e.streamTarget
    have run := MplexHeader.RISCV64.execute_call (applyPeerWrites m writes) _ (streamResume c.base) (-19114#21)
      (by rw [applyPeerWrites_regs]; exact (prepareRead (by decide)).trans pc)
      (by rw [applyPeerWrites_regs,link]) aligned
      profW.compressed
    rwa [target,peerPut,peerPut] at run
  have next : (put (put m .nextPC (streamEntry c.base)) .x1 (streamResume c.base)).regs.get? .nextPC =
      some (streamEntry c.base) := by
    rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x1)]
    exact read_put _ _ _
  exact ⟨e.closedRetire stable loaded 5 pc effect _ next,
    ((preStable.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl, loaded.memory rfl⟩

theorem streamJumpOther (c : Call) (s : Machine) (r : Register)
    (a : r ≠ .PC) (b : r ≠ .x1) (d : r ≠ .nextPC) :
    (streamJump c s).regs.get? r = s.regs.get? r := by
  unfold streamJump
  rw [read_put_other _ _ _ _ a, read_put_other _ _ _ _ b, read_put_other _ _ _ _ d, prepareRead d]

end Libp2p.GossipInReady.RISCV64
