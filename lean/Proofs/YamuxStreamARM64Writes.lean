import Proofs.YamuxStreamARM64Calls
namespace Libp2p.YamuxStream.ARM64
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

def Before (s : State) (m n : Memory) :=
  ∀ y, ¬scratch s y → ¬Contains (out s) 8 y → Memory.read8 m y = Memory.read8 n y

theorem sameStore (p v y : Word) (h : Memory.read8 m y = Memory.read8 n y ∨ Contains p 8 y) :
    Memory.read8 (Memory.write64 m p v) y = Memory.read8 (Memory.write64 n p v) y := by

  rcases h with h|⟨⟨j,hj⟩,rfl⟩
  · simp only [Memory.write64,PeerEvict.ARM64.readByteWrite,h]
  have idx : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Memory.write64,PeerEvict.ARM64.readByteWrite]

theorem Same.short (h : Same s m n) (p : Word) (v : BitVec 32) :
    Same s (m.write32 p v) (n.write32 p v) := by
  intro y hy
  simp only [Memory.write32,PeerEvict.ARM64.readByteWrite,h y hy]

theorem Same.put (h : Same s m n) (p v : Word) :
    Same s (Memory.write64 m p v) (Memory.write64 n p v) :=
  fun y hy => sameStore _ _ _ (.inl (h y hy))

theorem Before.put (h : Before s m n) (p v : Word) :
    Before s (Memory.write64 m p v) (Memory.write64 n p v) :=
  fun y hy ho => sameStore _ _ _ (.inl (h y hy ho))

theorem Before.publish (h : Before s m n) (v : Word) :
    Same s (Memory.write64 m (out s) v) (Memory.write64 n (out s) v) := by
  intro y hy
  by_cases ho : Contains (out s) 8 y
  · exact sameStore _ _ _ (.inr ho)
  exact sameStore _ _ _ (.inl (h y hy ho))

theorem Before.clear (h : Before s m n) (row : Word) (k : Nat) :
    Before s (AllocSlot.clear Memory.write64 row m k) (AllocSlot.clear Memory.write64 row n k) := by
  induction k generalizing m n row with
  | zero => exact h
  | succ k ih => exact ih (h.put _ _) _

theorem Before.reserve (h : Before s m n) (p : Word) (u : AllocSlot.Request) :
    Same s (AllocSlot.reference Memory.write64 p (out s) u m) (AllocSlot.reference Memory.write64 p (out s) u n) := by
  unfold AllocSlot.reference
  split
  · exact h.publish _
  · exact ((h.put _ _).clear _ _).publish _

theorem Before.create (h : Before s m n) (p : Word) (u : StreamNew.Request) :
    Same s (StreamNew.reference Memory.write64 p (out s) u m) (StreamNew.reference Memory.write64 p (out s) u n) := by
  have eq := h.reserve p u.table
  unfold StreamNew.reference
  split
  · exact eq
  · unfold StreamNew.link StreamNew.populate
    simp only
    split <;> repeat' first | exact eq | apply Same.put

theorem Same.queue (h : Same s m n) (p : Word) (u : Request) :
    Same s (enqueue Memory.write64 Memory.write32 p u m) (enqueue Memory.write64 Memory.write32 p u n) := by
  unfold enqueue
  split
  · exact (h.short _ _).put _ _
  · exact h

theorem Before.move (h : Before s m s.mem) (g : Stable (scratch s) m n) :
    Before s n s.mem := by
  intro y hy ho
  refine Eq.trans ?_ (h y hy ho)
  simp only [Memory.read8,g.2.2.2 y hy]

theorem Before.output (h : Before s m s.mem) (v : Word) :
    Before s (Memory.write64 m (out s) v) s.mem := by
  have st : Stable (Contains (out s) 8) m (Memory.write64 m (out s) v) :=
    (Stable.refl _ _).word (fun _ x => x)
  intro y hy ho
  refine Eq.trans ?_ (h y hy ho)
  simp only [Memory.read8,st.2.2.2 y ho]

theorem Before.stack (h : Before s m s.mem) (p v : Word)
    (fit : ∀ y, Contains p 8 y → scratch s y) :
    Before s (Memory.write64 m p v) s.mem :=
  h.move ((Stable.refl _ _).word fit)

theorem initialBefore (s : State) (q : Request) :
    Before s (initial s q) s.mem := by
  have start : Before s s.mem s.mem := fun _ _ _ => rfl
  have ready := start.move (widen (pre4 s q) (fun _ g => .inl g))
  exact ready

theorem foundBefore (s : State) (q : Request) :
    Before s (found s q) s.mem :=
  (initialBefore s q).output _

theorem againBefore (s : State) (q : Request) :
    Before s (again s q) s.mem := by
  apply Before.stack _ _ _ (fun _ g => .inl (frameWord s 56 (by decide) g))
  exact foundBefore s q

theorem creatingBefore (s : State) (q : Request) :
    Before s (creating s q) s.mem := by
  apply Before.stack _ _ _ (fun _ g => .inl (frameWord s 40 (by decide) g))
  apply Before.stack _ _ _ (fun _ g => .inl (frameWord s 72 (by decide) g))
  exact foundBefore s q

end Libp2p.YamuxStream.ARM64
