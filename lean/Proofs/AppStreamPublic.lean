import Reference.AppStream
import Proofs.SlotReference

namespace Libp2p.AppStream

theorem sameChoice {extent : Nat} {g : Stream.Geometry} (valid : Stream.Valid extent g)
    {r t : Nat → BitVec 64} {h k : BitVec 64} (input : h = k)
    (same : ∀ i, i + 8 ≤ extent → i % 8 = 0 → r i = t i) :
    Stream.lookup g r h = Stream.lookup g t k ∧
    (Stream.lookup g t k ≠ 0 → ∀ f, f % 8 = 0 → f + 8 ≤ Stream.stride →
      r (Stream.lookup g t k + f) = t (Stream.lookup g t k + f)) := by
  subst k
  constructor
  · apply lookupLive_congr
    intro validIndex
    apply same
    · have bound := valid.inState
      unfold Stream.stride at *
      omega
    · have aligned := valid.aligned
      unfold Stream.stride
      omega
  · intro live f aligned bound
    obtain ⟨start, fits⟩ := liveOffset_geometry valid t h live
    apply same _ (by omega)
    rw [Nat.add_mod, start, aligned]

end Libp2p.AppStream
