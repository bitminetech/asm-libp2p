import Models.YamuxFrameHistory
import Proofs.YamuxFrameBuffers

namespace Libp2p.YamuxFrame
open Arm64
variable {a : Args} {m n : Memory} {p v : Word} {i : Nat}

theorem carry {before : States a} (h : before (project a m)) (w : Untouched a m n) :
    before (project a n) := by
  have eq : project a n = project a m := funext fun x => w x.val x.property
  rw [eq]
  exact h

theorem ReadOnly.keep (h : ReadOnly a m) (w : Untouched a m n) : ReadOnly a n := by
  have stable := w.buffer (p:=a.input) (n:=8) (by simp [Args.buffers])
  exact ⟨stable.whole.trans h.selected⟩

theorem Geometry.apart (g : Geometry a) : disjoint a.state a.extent a.input 8 := by
  have h := g.separate
  simp only [Args.buffers,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at h
  exact h.1.1

theorem ReadOnly.set (g : Geometry a) (h : ReadOnly a m) (fit : i+8 ≤ 1680) (v : Word) :
    ReadOnly a (m.write64 (a.connection+word i) v) := by
  have stable := keepStore m v ((g.apart.left g.valid).left fit)
  exact ⟨stable.whole.trans h.selected⟩

end Libp2p.YamuxFrame
