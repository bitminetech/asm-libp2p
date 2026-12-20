import Models.MplexFrameHistory
import Proofs.MplexFrameBuffers

namespace Libp2p.MplexFrame
open Arm64
variable {a : Args} {m n : Memory} {p v : Word} {i : Nat}

theorem carry {before : States a} (h : before (project a m)) (w : Untouched a m n) :
    before (project a n) := by
  have eq : project a n = project a m := funext fun x => w x.val x.property
  rw [eq]
  exact h

theorem ReadOnly.keep (h : ReadOnly a m) (w : Untouched a m n) : ReadOnly a n := by
  have stable := w.buffer (p:=a.input) (n:=24) (by simp [Args.buffers])
  refine ⟨?_,?_,?_⟩
  · exact (Unchanged.whole (fun x hx => stable x (hx.within (by decide)))).trans h.selected
  · exact (stable.part (i:=8) (k:=8) (by decide)).whole.trans h.header
  · exact (stable.part (i:=16) (k:=8) (by decide)).whole.trans h.length

theorem Geometry.apart (g : Geometry a) : disjoint a.state a.extent a.input 24 := by
  have h := g.separate
  simp only [Args.buffers,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at h
  exact h.1.1

theorem ReadOnly.set (g : Geometry a) (h : ReadOnly a m) (fit : i+8 ≤ 1680) (v : Word) :
    ReadOnly a (m.write64 (a.connection+word i) v) := by
  have stable := keepStore m v ((g.apart.left g.valid).left fit)
  refine ⟨?_,?_,?_⟩
  · exact (Unchanged.whole (fun x hx => stable x (hx.within (by decide)))).trans h.selected
  · exact (stable.part (i:=8) (k:=8) (by decide)).whole.trans h.header
  · exact (stable.part (i:=16) (k:=8) (by decide)).whole.trans h.length

theorem Geometry.headFits (g : Geometry a) (x : Word) (hx : covers (a.connection+1520) 8 x) :
    covers a.state a.extent x :=
  (hx.slice (i:=1520) (m:=1680) (by decide)).slice g.valid

theorem keepHead (m : Memory) (v : Word) (i : Nat) (h : i+8 ≤ 1520) (p : Word) :
    (m.write64 (p+word i) v).read64 (p+1520) = m.read64 (p+1520) :=
  (keepStore m v (separateOffsets (i:=i) (j:=1520) p (by omega) (by decide) (.inl h))).whole

end Libp2p.MplexFrame
