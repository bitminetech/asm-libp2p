import Models.YamuxFrameRISCV64Route
import Proofs.YamuxFrameRISCV64Links
import Proofs.YamuxFrameRISCV64Gossip
import Proofs.YamuxFrameRISCV64Parcel
import Proofs.YamuxFrameSource
import Proofs.YamuxFrameRISCV64Branch3
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem putPrev (e : Boundary c p s) (d : ReleaseData c.a m)
    (h : At c p s t (c.base+612)) (tr : Tracked c.a c.frame m (view p t) (body c.a.q.finish))
    (t0 : t.regs.get? .x10 = some (c.a.state))
    (t3 : t.regs.get? .x13 = some (c.a.row)) :
    ∃ u, Segment c.base c.caller t (putPrevEvents c) u ∧
      At c p s u (c.base+652) ∧ Tracked c.a c.frame m (view p u) (left c.a.q.finish) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) := by
  obtain ⟨a,ra,ha,ma,a0,a3,a5,a7⟩ := loadPrev e h t0 t3
    d.prev.fits (d.prev.get tr.1) d.streams.fits (d.streams.get tr.1)
  have ta : Tracked c.a c.frame m (view p a) (previous c.a.q.finish) := (remember e tr 168 (c.a.q.finish.kill.free.prev) (by decide) (by decide) (by decide)).move ma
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

theorem putNext (e : Boundary c p s) (d : ReleaseData c.a m)
    (h : At c p s t (c.base+652)) (tr : Tracked c.a c.frame m (view p t) (left c.a.q.finish))
    (t0 : t.regs.get? .x10 = some (c.a.state))
    (t3 : t.regs.get? .x13 = some (c.a.row))
    (t5 : t.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams)) :
    ∃ u, Segment c.base c.caller t (putNextEvents c) u ∧
      At c p s u (c.base+696) ∧ Tracked c.a c.frame m (view p u) (right c.a.q.finish) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) := by
  obtain ⟨a,ra,ha,ma,a0,a3,a5,a7⟩ := loadNext e h t0 t3 t5
    d.next.fits (d.next.get tr.1)
  have ta : Tracked c.a c.frame m (view p a) (following c.a.q.finish) := (remember e (remember e tr 160 (c.a.q.finish.kill.free.next) (by decide) (by decide) (by decide)) 112 (0) (by decide) (by decide) (by decide)).move ma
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

end Libp2p.YamuxFrame.RISCV64
