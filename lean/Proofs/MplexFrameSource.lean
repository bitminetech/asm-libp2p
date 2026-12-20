import Models.MplexFrameSource
import Proofs.MplexFrameParcel

namespace Libp2p.MplexFrame
variable {a : Args} {m n : Arm64.Memory} {p v : Word}

theorem SourceWord.get (h : SourceWord a m p v) (w : Untouched a m n) : n.read64 p = v :=
  (Unchanged.whole (fun x hx => w.buffer (by simp [Args.buffers]) x (h.fits x hx))).trans h.value

theorem startFrame (f : Word) (saved : m.read64 (f+48) = word a.q.finish.connection) :
    Tracked a f m m (updateWord emptyWords 48 (word a.q.finish.connection)) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro k v h
  simp only [updateWord,emptyWords] at h
  split at h
  · rename_i eq
    subst k
    obtain rfl := Option.some.inj h
    exact ⟨by decide,by decide,by decide,saved⟩
  · cases h

end Libp2p.MplexFrame
