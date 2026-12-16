import Proofs.ScoreDuplicateARM64Memory
namespace Libp2p.ScoreDuplicate.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

def Same (s : State) (m n : Memory) :=
  ∀ y, ¬scratch s y → Memory.read8 m y = Memory.read8 n y

theorem sameStore (p v y : Word) (h : Memory.read8 m y = Memory.read8 n y ∨ Contains p 8 y) :
    Memory.read8 (Memory.write64 m p v) y = Memory.read8 (Memory.write64 n p v) y := by

  rcases h with h|⟨⟨j,hj⟩,rfl⟩
  · simp only [Memory.write64,PeerEvict.ARM64.readByteWrite,h]
  have idx : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Memory.write64,PeerEvict.ARM64.readByteWrite]

theorem Same.put (h : Same s m n) (p v : Word) :
    Same s (Memory.write64 m p v) (Memory.write64 n p v) :=
  fun y hy => sameStore _ _ _ (.inl (h y hy))


theorem Same.ofScratch (h : Stable (scratch s) s.mem m) : Same s m s.mem := by
  intro y hy
  simp only [Memory.read8,h.2.2.2 _ hy]

theorem Same.putHalf (h : Same s m n) (p : Word) (v : BitVec 16) :
    Same s (half m p v) (half n p v) := by
  intro y hy
  simp only [ARM64.half,Memory.write16,PeerEvict.ARM64.readByteWrite,h y hy]

theorem Same.score (h : Same s m n) (q : Request) :
    Same s (reference .arm64 Memory.write64 half (ptr s) q m) (reference .arm64 Memory.write64 half (ptr s) q n) := by
  unfold reference appendPeer ScoreDelivery.reference ScoreDelivery.meshStep ScoreDelivery.firstStep ScoreInvalid.reference
  repeat first | exact h | apply Same.put | exact h.putHalf _ _ | split

theorem gridWord {d : ScoreDelivery.Request} (v : ScoreDelivery.Valid d)
    (size : d.size = q.extent) (k : Nat) (hk : k+8 ≤ 64) (y : Word)
    (hy : Contains (ScoreDelivery.cell (ptr s) d + word k) 8 y) : Rest s q y := by
  have fits := PeerTopicAt.recordFits v.grid v.peer v.topic
  unfold PeerTopicAt.recordSize at fits
  rw [ScoreDelivery.cellEq,BitVec.add_assoc] at hy
  unfold ScoreDelivery.word word at hy
  rw [← BitVec.ofNat_add] at hy
  right
  exact subrange _ (by omega) hy

theorem positive (h : Stable (Rest s q) (saved s) m) (v : ScoreDelivery.Valid (delivery q)) :
    Stable (Rest s q) (saved s) (ScoreDelivery.reference .arm64 Memory.write64 (ptr s) (delivery q) m) := by
  have head : Stable (Rest s q) (saved s)
      (ScoreDelivery.firstStep .arm64 Memory.write64 (ptr s) (delivery q) m) := by
    unfold ScoreDelivery.firstStep
    split
    · exact h
    · exact Stable.word h (gridWord v rfl 24 (by decide))
  unfold ScoreDelivery.reference ScoreDelivery.meshStep
  split
  · split
    · exact Stable.word head (gridWord v rfl 32 (by decide))
    · exact head
  · exact h

theorem negative (h : Stable (Rest s q) (saved s) m) (v : ScoreInvalid.Valid (reject q)) :
    Stable (Rest s q) (saved s) (ScoreInvalid.reference .arm64 Memory.write64 (ptr s) (reject q) m) := by
  unfold ScoreInvalid.reference
  split
  · refine Stable.word h ?_
    intro y hy
    right
    rw [ScoreInvalid.cellEq] at hy
    exact subrange _ (ScoreInvalid.inside v) hy
  · exact h

end Libp2p.ScoreDuplicate.ARM64
