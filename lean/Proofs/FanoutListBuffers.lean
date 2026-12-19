import Proofs.FanoutListTransport

namespace Libp2p.FanoutList
open Arm64

variable {a : Args} {m t u : Memory} {x p : Word} {n : Nat} {P : Word → Prop}

theorem Args.data_of (h : (p,n) ∈ a.buffers) (hx : covers p n x) : a.data x :=
  ⟨p,n,h,hx⟩

theorem Args.editData (g : Geometry a) (h : a.edit p) (hx : covers p 8 x) : a.data x := by
  rcases h with rfl|rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩
  · exact data_of (p := a.topic) (n := 456) (by simp [buffers]) (covers.slice (i := 304) hx (by decide))
  · exact data_of (p := a.topic) (n := 456) (by simp [buffers]) (covers.slice (i := 296) hx (by decide))
  · exact data_of (p := a.transfer) (n := 48) (by simp [buffers]) (hx.within (by decide))
  · exact data_of (p := a.transfer) (n := 48) (by simp [buffers]) (covers.slice (i := 16) hx (by decide))
  · exact data_of (p := a.transfer) (n := 48) (by simp [buffers]) (covers.slice (i := 32) hx (by decide))
  · have := g.columnFit hi
    exact data_of (p := a.column) (n := Candidates.columnBytes (initial a.q))
      (by simp [buffers]) (covers.slice (i := a.q.stride*i) hx (by omega))

theorem Args.writesData (g : Geometry a) (h : a.writes x) : a.data x := by
  rcases h with ⟨p,h,hx⟩|xs|counter
  · exact editData g h hx
  · have := g.count
    exact data_of (p := a.list) (n := 262144) (by simp [buffers]) (xs.within (by omega))
  · exact data_of (p := a.drbg) (n := 40) (by simp [buffers]) (covers.slice (i := 32) counter (by decide))

theorem Scanned.writes (h : Scanned a x) : a.writes x :=
  h.elim (fun hc => .inl ⟨_,.inr (.inr (.inl rfl)),hc⟩) (fun hl => .inr (.inl hl))

theorem Reordered.writes (h : Reordered a x) : a.writes x :=
  h.elim (fun hc => .inr (.inr hc)) (fun hl => .inr (.inl hl))

theorem Guarded.buffer (h : Guarded a m t P) (mem : (p,n) ∈ a.buffers)
    (off : ∀ x, covers p n x → ¬P x) : Unchanged m t p n :=
  fun y hy => h y (Args.data_of mem hy) (off _ hy)

def Untouched (a : Args) (m t : Memory) := ∀ x, a.data x → t.read8 x = m.read8 x

theorem Untouched.buffer (h : Untouched a m t) (mem : (p,n) ∈ a.buffers) :
    Unchanged m t p n := fun _ hx => h _ (Args.data_of mem hx)

theorem Untouched.trans (h : Untouched a m t) (f : Untouched a t u) : Untouched a m u :=
  fun y hy => (f y hy).trans (h y hy)

theorem Untouched.start (h : Untouched a m t) (g : Geometry a)
    (e : Inputs a m.read64 m.read32 m.read8) :
    Started a (t.write64 (a.topic+304) a.q.now) :=
  FanoutList.start g e ⟨h.buffer (by simp [Args.buffers]),h.buffer (by simp [Args.buffers])⟩
    (h.buffer (by simp [Args.buffers])) (h.buffer (by simp [Args.buffers]))
    (h.buffer (by simp [Args.buffers]))

theorem Untouched.collected (h : Untouched a m t) (g : Geometry a) (e : Collected a m) :
    Collected a t := by
  have tab : Table a m t := ⟨h.buffer (by simp [Args.buffers]),h.buffer (by simp [Args.buffers])⟩
  have ctrl := h.buffer (p := a.transfer) (n := 48) (by simp [Args.buffers])
  exact ⟨⟨e.toRetained.fields (h.buffer (by simp [Args.buffers])) ctrl,
    tab.inputs g _ rfl rfl e.inputs,(h.buffer (by simp [Args.buffers])).seed e.seed⟩,
    (h.buffer (by simp [Args.buffers])).list g e.contents,
    (Unchanged.whole (fun _ hx => ctrl _ (hx.within (by decide)))).trans e.count⟩

theorem Untouched.choosing (h : Untouched a m t) (g : Geometry a) (e : Choosing a m) :
    Choosing a t := by
  have tab : Table a m t := ⟨h.buffer (by simp [Args.buffers]),h.buffer (by simp [Args.buffers])⟩
  have ctrl := h.buffer (p := a.transfer) (n := 48) (by simp [Args.buffers])
  have retain := e.toRetained.fields (h.buffer (by simp [Args.buffers])) ctrl
  exact ⟨⟨retain,tab.inputs g _ rfl rfl e.inputs,(h.buffer (by simp [Args.buffers])).seed e.seed⟩,
    (Unchanged.whole (fun _ hx => ctrl _ (hx.within (by decide)))).trans e.transfer.1,retain.stride,
    (ctrl.part (i := 16) (by decide)).whole.trans e.transfer.2.2.1,retain.refuse,
    (ctrl.part (i := 32) (by decide)).whole.trans e.transfer.2.2.2.2.1,retain.now⟩

theorem Untouched.ready (h : Untouched a m t) (g : Geometry a) (e : Ready a m)
    (r : Candidates.Transfer m.read64 a.transfer (finalScan a.q)) :
    Ready a t ∧ Candidates.Transfer t.read64 a.transfer (finalScan a.q) := by
  have tab : Table a m t := ⟨h.buffer (by simp [Args.buffers]),h.buffer (by simp [Args.buffers])⟩
  have ctrl := h.buffer (p := a.transfer) (n := 48) (by simp [Args.buffers])
  have topic := h.buffer (p := a.topic) (n := 456) (by simp [Args.buffers])
  have gen := h.buffer (p := a.drbg) (n := 40) (by simp [Args.buffers])
  have retain := e.toRetained.fields topic ctrl
  exact ⟨⟨retain,tab.inputs g _ rfl rfl e.inputs,(topic.part (i := 296) (by decide)).whole.trans e.size,
    (gen.part (i := 32) (by decide)).whole.trans e.counter⟩,
    (Unchanged.whole (fun _ hx => ctrl _ (hx.within (by decide)))).trans r.1,retain.stride,
    (ctrl.part (i := 16) (by decide)).whole.trans r.2.2.1,retain.refuse,
    (ctrl.part (i := 32) (by decide)).whole.trans r.2.2.2.2.1,retain.now⟩

end Libp2p.FanoutList
