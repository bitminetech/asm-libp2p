import Proofs.CtlPruneAddress

namespace Libp2p.CtlPrune
open Arm64
variable {a : Args} {m t : Memory} {i : Nat}

theorem Untouched.header (h : Untouched a m t) (d : Header a m.read64) :
    Header a t.read64 := by
  have u := h.buffer (p := a.request) (n := 48) (by simp [Args.buffers])
  exact ⟨(Unchanged.whole (fun _ hx => u _ (hx.within (by decide)))).trans d.1,
    (u.part (i := 8) (by decide)).whole.trans d.2.1,
    (u.part (i := 16) (by decide)).whole.trans d.2.2.1,
    (u.part (i := 24) (by decide)).whole.trans d.2.2.2.1,
    (u.part (i := 32) (by decide)).whole.trans d.2.2.2.2.1,
    (u.part (i := 40) (by decide)).whole.trans d.2.2.2.2.2⟩

theorem Untouched.topic (h : Untouched a m t) (hi : i < a.q.count) :
    Unchanged m t (a.topic i) 456 := fun _ hx => h _ (Args.topicData hi hx)

theorem Untouched.cell (h : Untouched a m t) (hi : i < a.q.count) :
    Unchanged m t (a.cell i) 64 := fun _ hx => h _ (Args.cellData hi hx)

theorem Unchanged.start {p : Word} {n : Nat} (h : Unchanged m t p n) (ok : 8 ≤ n) :
    t.read64 p = m.read64 p := Unchanged.whole fun _ hx => h _ (hx.within ok)

theorem Untouched.inputs (h : Untouched a m t) (g : Geometry a)
    (d : Inputs a m.read64 m.read8) : Inputs a t.read64 t.read8 := by
  have req := h.buffer (p := a.request) (n := 48) (by simp [Args.buffers])
  refine ⟨h.header d.header,?_,?_,?_,?_,?_⟩
  · intro j hj
    have byte : a.data (a.cursor j) := by
      refine Args.data_of (p := a.input) (n := a.q.offset+a.q.input.length)
        (by simp [Args.buffers]) ⟨a.q.offset+j, by omega, ?_⟩
      rw [Args.cursor,Args.source,word,BitVec.ofNat_add,BitVec.add_assoc]
    exact (h _ byte).trans (d.payload j hj)
  · intro j hj
    have row := h.topic hj
    have col := h.cell hj
    obtain ⟨f,count⟩ := d.records j hj
    exact ⟨⟨(req.part (i := 40) (by decide)).whole.trans f.scoringValue,
      (row.start (by decide)).trans f.used,(row.part (i := 8) (by decide)).whole.trans f.flags,
      (col.start (by decide)).trans f.member,(req.part (i := 32) (by decide)).whole.trans f.now,
      (col.part (i := 8) (by decide)).whole.trans f.graft,
      (row.part (i := 408) (by decide)).whole.trans f.activation,
      (col.part (i := 32) (by decide)).whole.trans f.deliveries,
      (row.part (i := 392) (by decide)).whole.trans f.threshold,
      (col.part (i := 40) (by decide)).whole.trans f.failure⟩,
      (row.part (i := 288) (by decide)).whole.trans count⟩
  · exact fun j hj => ((h.topic hj).part (i := 16) (by decide)).whole.trans (d.sizes j hj)
  · intro j hj k hk
    have := g.names j hj
    exact ((h.topic hj).part (i := 32) (k := 256) (by decide) _ ⟨k,by omega,rfl⟩).trans (d.names j hj k hk)
  · exact fun j hj => ((h.cell hj).part (i := 16) (by decide)).whole.trans (d.backoff j hj)

end Libp2p.CtlPrune
