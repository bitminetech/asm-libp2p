import Models.YamuxFrameRISCV64Route
import Proofs.YamuxFrameRISCV64Gossip
import Proofs.YamuxFrameRISCV64Parcel
import Proofs.YamuxFrameSource
import Proofs.YamuxFrameRISCV64Branch4
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem putPeer (e : Boundary c p s) (d : ReleaseData c.a m)
    (h : At c p s t (c.base+696)) (tr : Tracked c.a c.frame m (view p t) (right c.a.q.finish))
    (t0 : t.regs.get? .x10 = some (c.a.state))
    (t3 : t.regs.get? .x13 = some (c.a.row)) :
    ∃ u, Segment c.base c.caller t (putPeerEvents c) u ∧
      At c p s u (c.base+780) ∧ Tracked c.a c.frame m (view p u) (packet c.a.q.finish) ∧
      u.regs.get? .x10 = some (c.a.state) := by
  obtain ⟨a,ra,ha,ma,a0,a3,a6⟩ := getKind e h t0 t3 d.kind.fits (d.kind.get tr.1)
  have ta : Tracked c.a c.frame m (view p a) (blank c.a.q.finish) := (remember e tr 120 (0) (by decide) (by decide) (by decide)).move ma
  by_cases kind : c.a.q.finish.kill.free.kind = 1 ∨ c.a.q.finish.kill.free.kind = 2
  · obtain ⟨b,rb,hb,mb,b0,b3⟩ := otherKindNo e ha a6 ((gossipKind _).mpr kind)
    obtain ⟨g,rg,hg,mg,g0,g6⟩ := getPeer e hb (b0.trans a0) (b3.trans a3)
      (d.peer kind).fits ((d.peer kind).get (ta.move mb).1)
    have tg := (ta.move mb).move mg
    by_cases none : c.a.q.finish.kill.free.peer = -1
    · obtain ⟨u,ru,hu,mu,u0⟩ := noPeerYes e hg g6 none
      simp only [putPeerEvents,packet,if_pos kind,if_pos none,if_neg (show
        ¬((c.a.q.finish.kill.free.kind = 1 ∨ c.a.q.finish.kill.free.kind = 2) ∧
          c.a.q.finish.kill.free.peer ≠ -1) from fun h => h.2 none)]
      exact ⟨u,(((ra.append rb).append rg).append ru),hu,tg.move mu,u0.trans g0⟩
    · obtain ⟨j,rj,hj,mj,j0,j6⟩ := noPeerNo e hg g6 none
      have tj := tg.move mj
      have peer := d.gossip kind none
      obtain ⟨k,rk,hk,mk,k0,k6⟩ := locatePeer e hj (j0.trans g0) (j6.trans g6)
        peer.peers.fits (peer.peers.get tj.1)
      rw [peerValue _ ⟨kind,none⟩] at mk
      have tk : Tracked c.a c.frame m (view p k) (located c.a.q.finish) := (remember e tj 120 (word (StreamFree.gossip c.a.q.finish.kill.free)) (by decide) (by decide) (by decide)).move mk
      obtain ⟨u,ru,hu,mu,u0⟩ := copyPeer e hk k0 k6
        peer.outbound.fits (peer.outbound.get tk.1) peer.inbound.fits (peer.inbound.get tk.1) peer.flags.fits (peer.flags.get tk.1)
      simp only [putPeerEvents,packet,if_pos kind,if_neg none,if_pos (And.intro kind none)]
      exact ⟨u,(((((ra.append rb).append rg).append rj).append rk).append ru),hu,(remember e (remember e (remember e tk 200 (c.a.q.finish.kill.free.outbound) (by decide) (by decide) (by decide)) 208 (c.a.q.finish.kill.free.inbound) (by decide) (by decide) (by decide)) 216 (c.a.q.finish.kill.free.flags) (by decide) (by decide) (by decide)).move mu,u0⟩
  · obtain ⟨u,ru,hu,mu,u0⟩ := otherKindYes e ha a6 (by
      rw [BitVec.le_def]
      apply Nat.le_of_not_lt
      exact fun lt => kind ((gossipKind _).mp lt))
    simp only [putPeerEvents,packet,if_neg kind,if_neg (show
      ¬((c.a.q.finish.kill.free.kind = 1 ∨ c.a.q.finish.kill.free.kind = 2) ∧
        c.a.q.finish.kill.free.peer ≠ -1) from fun h => kind h.1)]
    exact ⟨u,ra.append ru,hu,ta.move mu,u0.trans a0⟩

end Libp2p.YamuxFrame.RISCV64
