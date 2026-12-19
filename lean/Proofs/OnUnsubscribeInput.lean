import Proofs.OnUnsubscribeBuffers

namespace Libp2p.OnUnsubscribe
open Arm64

theorem Inputs.keep {a : Args} {m t : Memory} (g : Geometry a) (f : Inputs a m.read64 m.read8)
    (h : Untouched a m t) : Inputs a t.read64 t.read8 := by
  have input := h.buffer (p:=a.input) (n:=24+a.q.name.length) (by simp [Args.buffers])
  have state := h.buffer (p:=a.state) (n:=a.extent) (by simp [Args.buffers])
  have time := h.buffer (p:=a.now) (n:=8) (by simp [Args.buffers])
  have topic (i) (hi : i < a.q.count) : Unchanged m t (a.topic i) 456 :=
    fun _ hx => h _ (Args.writesData (Args.topicData g hi hx))
  have cap := g.layout
  have area (n : Nat) (small : n+8 ≤ 2048) := (state.part (i:=n) (k:=8) (by omega)).whole
  refine ⟨(input.part (i:=16) (k:=8) (by omega)).whole.trans f.size,?_,
    (area 1344 (by decide)).trans f.table,(area 1352 (by decide)).trans f.count,
    (area 1328 (by decide)).trans f.start,(area 1336 (by decide)).trans f.peers,
    (area 1360 (by decide)).trans f.matrix,(area 840 (by decide)).trans f.duration,
    (area 920 (by decide)).trans f.scoring,time.whole.trans f.time,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    exact ((input.part (i:=24) (k:=a.q.name.length) (by omega)) _ ⟨j,hj,rfl⟩).trans (f.payload j hj)
  · intro i hi
    exact (Unchanged.whole (p:=a.topic i) (fun _ hx => topic i hi _ (hx.within (by decide)))).trans (f.used i hi)
  · intro i hi
    exact ((topic i hi).part (i:=8) (k:=8) (by decide)).whole.trans (f.flags i hi)
  · intro i hi use
    exact ((topic i hi).part (i:=16) (k:=8) (by decide)).whole.trans (f.sizes i hi use)
  · intro i hi use j hj
    have := g.names i hi use
    exact (((topic i hi).part (i:=32) (k:=256) (by decide)) _ ⟨j,by omega,rfl⟩).trans (f.names i hi use j hj)
  · intro i hi
    have r := topic i (targetBound hi.1)
    obtain ⟨p,q,u⟩ := f.counters i hi
    exact ⟨(r.part (i:=312) (k:=8) (by decide)).whole.trans p,
      (r.part (i:=288) (k:=8) (by decide)).whole.trans q,
      (r.part (i:=296) (k:=8) (by decide)).whole.trans u⟩
  · intro i hi j hj
    have intact : Unchanged m t (a.cell i j) 8 := fun x hx => h x (Args.writesData (g.cells i hi j hj x (hx.within (by decide))))
    exact intact.whole.trans (f.members i hi j hj)

end Libp2p.OnUnsubscribe
