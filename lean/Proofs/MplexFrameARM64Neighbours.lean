import Models.MplexFrameARM64Route
import Proofs.MplexFrameARM64Links
import Proofs.MplexFrameARM64Gossip
import Proofs.MplexFrameARM64Parcel
import Proofs.MplexFrameSource
import Proofs.MplexFrameARM64Branch3

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem putPrev (e : Boundary c s) (d : ReleaseData c.a m)
    (h : At c s t (c.base+564)) (tr : Tracked c.a c.frame m t.mem (body c.a.q.finish))
    (t0 : t.readReg64 .x0 = c.a.state)
    (t3 : t.readReg64 .x3 = c.a.row) :
    ∃ u, Segment c.base t (putPrevEvents c) u ∧
      At c s u (c.base+604) ∧ Tracked c.a c.frame m u.mem (left c.a.q.finish) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row ∧
      u.readReg64 .x5 = word c.a.q.finish.kill.free.streams := by
  obtain ⟨a,ra,ha,ma,a0,a3,a5,a7⟩ := loadPrev e h t0 t3
    d.prev.fits (d.prev.get tr.1) d.streams.fits (d.streams.get tr.1)
  have ta : Tracked c.a c.frame m a.mem (previous c.a.q.finish) := (remember e tr 168 (c.a.q.finish.kill.free.prev) (by decide) (by decide) (by decide)).move ma
  by_cases none : c.a.q.finish.kill.free.prev = -1
  · obtain ⟨b,rb,hb,mb,b0,b3,b5⟩ := noPrevYes e ha a7 none
    simp only [putPrevEvents,if_pos none]
    refine ⟨b,ra.append rb,hb,?_,b0.trans a0,b3.trans a3,b5.trans a5⟩
    apply (ta.move mb).change
    intro r v eq
    unfold left updateWord at eq
    split at eq
    · rename_i key
      subst r
      rw [StreamFree.left,if_pos none,word,BitVec.ofNat_add] at eq
      exact eq
    · exact eq
  · obtain ⟨b,rb,hb,mb,b0,b3,b5,b7⟩ := noPrevNo e ha a7 none
    obtain ⟨u,ru,hu,mu,u0,u3,u5⟩ :=
      linkPrev e hb (b0.trans a0) (b3.trans a3) (b5.trans a5) (b7.trans a7)
    rw [leftValue _ none] at mu
    simp only [putPrevEvents,if_neg none]
    exact ⟨u,(ra.append rb).append ru,hu,(remember e (ta.move mb) 104 (word (StreamFree.left c.a.q.finish.kill.free)) (by decide) (by decide) (by decide)).move mu,u0,u3,u5⟩

theorem putNext (e : Boundary c s) (d : ReleaseData c.a m)
    (h : At c s t (c.base+604)) (tr : Tracked c.a c.frame m t.mem (left c.a.q.finish))
    (t0 : t.readReg64 .x0 = c.a.state)
    (t3 : t.readReg64 .x3 = c.a.row)
    (t5 : t.readReg64 .x5 = word c.a.q.finish.kill.free.streams) :
    ∃ u, Segment c.base t (putNextEvents c) u ∧
      At c s u (c.base+648) ∧ Tracked c.a c.frame m u.mem (right c.a.q.finish) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row := by
  obtain ⟨a,ra,ha,ma,a0,a3,a5,a7⟩ := loadNext e h t0 t3 t5
    d.next.fits (d.next.get tr.1)
  have ta : Tracked c.a c.frame m a.mem (following c.a.q.finish) := (remember e (remember e tr 160 (c.a.q.finish.kill.free.next) (by decide) (by decide) (by decide)) 112 (0) (by decide) (by decide) (by decide)).move ma
  by_cases none : c.a.q.finish.kill.free.next = -1
  · obtain ⟨b,rb,hb,mb,b0,b3⟩ := noNextYes e ha a7 none
    simp only [putNextEvents,if_pos none]
    refine ⟨b,ra.append rb,hb,?_,b0.trans a0,b3.trans a3⟩
    apply (ta.move mb).change
    intro r v eq
    unfold right updateWord at eq
    split at eq
    · rename_i key
      subst r
      rw [StreamFree.right,if_pos none] at eq
      exact eq
    · exact eq
  · obtain ⟨b,rb,hb,mb,b0,b3,b5,b7⟩ := noNextNo e ha a7 none
    obtain ⟨u,ru,hu,mu,u0,u3⟩ :=
      linkNext e hb (b0.trans a0) (b3.trans a3) (b5.trans a5) (b7.trans a7)
    rw [rightValue _ none] at mu
    simp only [putNextEvents,if_neg none]
    exact ⟨u,(ra.append rb).append ru,hu,(remember e (ta.move mb) 112 (word (StreamFree.right c.a.q.finish.kill.free)) (by decide) (by decide) (by decide)).move mu,u0,u3⟩

end Libp2p.MplexFrame.ARM64
