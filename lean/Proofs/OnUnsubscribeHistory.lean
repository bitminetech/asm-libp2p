import Models.OnUnsubscribeHistory
import Proofs.OnUnsubscribeInput

namespace Libp2p.OnUnsubscribe
open Arm64
variable {a : Args} {m t u : Memory} {i : Nat}

theorem Untouched.projectEq (h : Untouched a m t) : project a m = project a t :=
  funext fun x => (h x.val x.property).symm

theorem Header.keep (g : Geometry a) (f : Header a m) (h : Untouched a m t) : Header a t := by
  have state := h.buffer (p:=a.state) (n:=a.extent) (by simp [Args.buffers])
  have time := h.buffer (p:=a.now) (n:=8) (by simp [Args.buffers])
  have := g.layout
  have area (n : Nat) (small : n+8 ≤ 2048) := (state.part (i:=n) (k:=8) (by omega)).whole
  exact ⟨(area 1328 (by decide)).trans f.start,(area 1336 (by decide)).trans f.peers,
    (area 1352 (by decide)).trans f.count,(area 1360 (by decide)).trans f.matrix,
    (area 840 (by decide)).trans f.duration,time.whole.trans f.now⟩

theorem setFlag (g : Geometry a) (found : active a.q i) (f : Inputs a m.read64 m.read8) :
    Header a (m.write64 (a.topic i+8) (cleared (a.q.topic i))) := by
  have hi := targetBound found.1
  have := g.layout
  have size := g.spans a.state a.extent (by simp [Args.buffers])
  have eq : a.topic i+8 = a.state + word (a.topicStart + 456 * i + 8) := by
    simp only [Args.topic,Args.topics,word,BitVec.add_assoc,BitVec.ofNat_add]; rfl
  have area (n : Nat) (small : n+8 ≤ 2048) :
      disjoint (a.topic i+8) 8 (a.state+word n) 8 := by
    rw [eq]
    exact separateOffsets _ (by omega) (by omega) (.inr (by omega))
  have apart : disjoint (a.topic i+8) 8 a.now 8 := by
    have sep := g.separate
    simp only [Args.buffers,List.pairwise_cons] at sep
    exact fun x hx => sep.2.1 (a.now,8) (by simp) x (Args.topicData g hi (hx.slice (i:=8) (by decide)))
  have before (n : Nat) (small : n+8 ≤ 2048) :=
    (keepStore m (cleared (a.q.topic i)) (area n small)).whole
  exact ⟨(before 1328 (by decide)).trans f.start,(before 1336 (by decide)).trans f.peers,
    (before 1352 (by decide)).trans f.count,(before 1360 (by decide)).trans f.matrix,
    (before 840 (by decide)).trans f.duration,(keepStore _ _ apart).whole.trans f.time⟩

theorem clearMask (t : Topic) :
    (t.flags &&& 18446744073709551614#64) &&& 18446744073709551603#64 = cleared t := by
  rw [BitVec.and_assoc]
  rfl

end Libp2p.OnUnsubscribe
