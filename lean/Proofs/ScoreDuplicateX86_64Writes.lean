import Proofs.ScoreDuplicateX86_64Memory
namespace Libp2p.ScoreDuplicate.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


def Same (s : Cpu) (m n : Mem) :=
  ∀ y, ¬scratch s y → Mem.read m y = Mem.read n y

theorem sameStore (p v y : Word) (h : Mem.read m y = Mem.read n y ∨ Region p 8 y) :
    Mem.read (write m p v) y = Mem.read (write n p v) y := by

  change (m.writeN p v 8).read y = (n.writeN p v 8).read y
  by_cases yes : Region p 8 y
  · obtain ⟨j,hj,rfl⟩ := yes
    exact (VarintLength.X86_64.read_written_byte m p v 8 j hj (by decide)).trans
      (VarintLength.X86_64.read_written_byte n p v 8 j hj (by decide)).symm
  have z (x : Mem) : (x.writeN p v 8).read y = x.read y :=
    VarintLength.X86_64.writeN_outside x p y v 8 (fun j hj he => yes ⟨j,hj,he⟩)
  exact (z m).trans ((h.resolve_right yes).trans (z n).symm)

theorem Same.put (h : Same s m n) (p v : Word) :
    Same s (write m p v) (write n p v) :=
  fun y hy => sameStore _ _ _ (.inl (h y hy))


theorem Same.ofScratch (h : Stable (scratch s) s.mem m) : Same s m s.mem := by
  intro y hy
  exact h _ hy

theorem Same.putHalf (h : Same s m n) (p : Word) (v : BitVec 16) :
    Same s (half m p v) (half n p v) := by
  intro y hy
  have eq := h y hy
  change (m.writeN p (v.setWidth 64) 2).read y = (n.writeN p (v.setWidth 64) 2).read y
  by_cases yes : Region p 2 y
  · obtain ⟨j,hj,rfl⟩ := yes
    exact (VarintLength.X86_64.read_written_byte m p (v.setWidth 64) 2 j hj (by decide)).trans
      (VarintLength.X86_64.read_written_byte n p (v.setWidth 64) 2 j hj (by decide)).symm
  have z (x : Mem) : (x.writeN p (v.setWidth 64) 2).read y = x.read y :=
    VarintLength.X86_64.writeN_outside x p y (v.setWidth 64) 2 (fun j hj he => yes ⟨j,hj,he⟩)
  exact (z m).trans (eq.trans (z n).symm)


theorem Same.score (h : Same s m n) (q : Request) :
    Same s (reference .x86_64 write half (ptr s) q m) (reference .x86_64 write half (ptr s) q n) := by
  unfold reference appendPeer ScoreDelivery.reference ScoreDelivery.meshStep ScoreDelivery.firstStep ScoreInvalid.reference
  split
  · exact (h.putHalf _ _).put _ _
  · split
    · split
      · split
        · split
          · exact h.put _ _
          · exact (h.put _ _).put _ _
        · split
          · exact h
          · exact h.put _ _
      · exact h
    · split
      · split
        · exact h.put _ _
        · exact h
      · exact h

theorem gridWord {d : ScoreDelivery.Request} (v : ScoreDelivery.Valid d)
    (size : d.size = q.extent) (k : Nat) (hk : k+8 ≤ 64) (y : Word)
    (hy : Region (ScoreDelivery.cell (ptr s) d + word k) 8 y) : Rest s q y := by
  have fits := PeerTopicAt.recordFits v.grid v.peer v.topic
  unfold PeerTopicAt.recordSize at fits
  rw [ScoreDelivery.cellEq,BitVec.add_assoc] at hy
  unfold ScoreDelivery.word word at hy
  rw [← BitVec.ofNat_add] at hy
  right; right
  exact sub _ (by omega) hy

theorem positive (h : Stable (Rest s q) (saved s) m) (v : ScoreDelivery.Valid (delivery q)) :
    Stable (Rest s q) (saved s) (ScoreDelivery.reference .x86_64 write (ptr s) (delivery q) m) := by
  have head : Stable (Rest s q) (saved s)
      (ScoreDelivery.firstStep .x86_64 write (ptr s) (delivery q) m) := by
    unfold ScoreDelivery.firstStep
    split
    · exact h
    · exact wrote h (gridWord v rfl 24 (by decide))
  unfold ScoreDelivery.reference ScoreDelivery.meshStep
  split
  · split
    · exact wrote head (gridWord v rfl 32 (by decide))
    · exact head
  · exact h

theorem negative (h : Stable (Rest s q) (saved s) m) (v : ScoreInvalid.Valid (reject q)) :
    Stable (Rest s q) (saved s) (ScoreInvalid.reference .x86_64 write (ptr s) (reject q) m) := by
  unfold ScoreInvalid.reference
  split
  · refine wrote h ?_
    intro y hy
    right; right
    rw [ScoreInvalid.cellEq] at hy
    exact sub _ (ScoreInvalid.inside v) hy
  · exact h

end Libp2p.ScoreDuplicate.X86_64
