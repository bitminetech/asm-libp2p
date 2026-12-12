import Reference.Peer

namespace Libp2p.OnAppScore

/-- The peer record stores P5 as an eight-byte little-endian value. -/
def fieldOffset : Nat := 120

structure ScoreIn where
  handle : BitVec 64
  bits : BitVec 64

/-- The checked event supplies a peer handle and the exact bits to store. -/
def update (g : Peer.Geometry) (readHeader : Nat → BitVec 64)
    (score : ScoreIn) : Option (Nat × BitVec 64) :=
  let offset := Peer.lookup g readHeader score.handle
  if offset = 0 then none else some (offset + fieldOffset, score.bits)

theorem update_in_state {g : Peer.Geometry} {extent : Nat} (valid : Peer.Valid extent g)
    (readHeader : Nat → BitVec 64) (score : ScoreIn)
    {atByte : Nat} {bits : BitVec 64} (hit : update g readHeader score = some (atByte, bits)) :
    atByte % 8 = 0 ∧ atByte + 8 ≤ extent ∧ bits = score.bits := by
  unfold update Peer.lookup at hit
  dsimp only at hit
  split at hit
  next inRange =>
    split at hit
    next matching =>
      have lower := valid.startAfterHeader
      have positive : g.start + Slot.Handle.index score.handle * Peer.stride ≠ 0 := by omega
      simp only [positive, if_false, Option.some.injEq, Prod.mk.injEq] at hit
      rcases hit with ⟨rfl, rfl⟩
      have table := valid.inState
      have aligned := valid.aligned
      change (g.start + Slot.Handle.index score.handle * 184 + 120) % 8 = 0 ∧
        g.start + Slot.Handle.index score.handle * 184 + 120 + 8 ≤ extent ∧
        score.bits = score.bits
      simp only [Peer.stride] at table
      refine ⟨?_, by omega, rfl⟩
      rw [Nat.add_mod, Nat.add_mod g.start]
      simp [aligned, Nat.mul_mod]
    next _ => simp at hit
  next _ => simp at hit

end Libp2p.OnAppScore
