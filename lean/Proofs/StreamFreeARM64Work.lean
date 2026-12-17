import Proofs.StreamFreeARM64Calls
namespace Libp2p.StreamFree.ARM64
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


theorem stateWord {p v : Word} (st : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ q.extent) (eq : p = ptr s+word i) :
    Stable (Rest s q) (saved s) (Memory.write64 m p v) := by
  rw [eq]
  exact st.word (fun _ g => .inl (subrange i hi g))

theorem heap {x : HeapFree.Request} (ok : HeapFree.Valid x) (eq : x.extent = q.extent)
    (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (HeapFree.expected Memory.write64 (ptr s) x m) := by
  have applyAll (m : Memory) (st : Stable (Rest s q) (saved s) m) (xs : List HeapFree.Edit)
      (hs : ∀ y ∈ xs, HeapFree.Slot x y.1) :
      Stable (Rest s q) (saved s) (HeapFree.applyEdits Memory.write64 (ptr s) m xs) := by
    induction xs generalizing m with
    | nil => exact st
    | cons y xs ih =>
      have fit := (hs y List.mem_cons_self).2
      exact ih _ (stateWord st _ (eq ▸ fit : y.1+8 ≤ q.extent) rfl)
        (fun _ h => hs _ (List.mem_cons_of_mem _ h))
  exact applyAll _ st _ (HeapFree.outcome ok).2.2

theorem privateWord {p v : Word} (st : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 48) (eq : p = frame s-48+word i) :
    Stable (Rest s q) (saved s) (Memory.write64 m p v) := by
  rw [eq]
  exact st.word (fun _ g => .inr (subrange i hi g))

theorem spilling (b : Word) (s : State) (q : Request) :
    Stable (Rest s q) (saved s) (spills b s q) := by
  unfold spills

  apply privateWord _ 32 (by decide) rfl
  apply privateWord _ 16 (by decide) rfl
  apply privateWord _ 8 (by decide) rfl
  apply privateWord _ 0 (by decide) (by simp [word])
  exact Stable.refl _ _

theorem afterQueue (e : CallBoundary b s q) :
    Stable (Rest s q) (saved s) (queued b s q) := by
  have fit : q.reset.slot+368 ≤ q.extent := by
    have := e.valid.reset.limit
    unfold Request.extent HeapFree.Request.extent
    omega
  have walk (xs : List StreamReset.Node) (ok : ∀ x ∈ xs, StreamReset.Member q.reset x)
      (m : Memory) (st : Stable (Rest s q) (saved s) m) :
      Stable (Rest s q) (saved s)
        (StreamReset.reference Memory.write64 (marshal s) (ptr s) q.reset xs m) := by
    induction xs generalizing m with
    | nil =>
      rw [StreamReset.reference]
      unfold StreamReset.finishState StreamReset.record
      apply stateWord _ (q.reset.slot+24) (by omega) (by simp only [word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
      apply stateWord _ (q.reset.slot+104) (by omega) (by simp only [word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
      exact stateWord st (q.reset.slot+96) (by omega) (by simp only [word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
    | cons x xs ih =>
      rw [StreamReset.reference]
      apply ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
      have z := ok x List.mem_cons_self
      unfold StreamReset.release marshal StreamReset.record
      apply heap z.valid (by simp only [Request.extent,HeapFree.Request.extent,HeapFree.Request.capacity,z.start,z.top])
      apply privateWord _ 24 (by decide) rfl
      exact stateWord st (q.reset.slot+88) (by omega) (by simp only [word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]; rfl)
  exact walk _ e.valid.reset.members _ (spilling b s q)

theorem afterRpc (e : CallBoundary b s q) :
    Stable (Rest s q) (saved s) (freed b s q) := by
  apply heap e.valid.rpc (by simp only [Request.extent,HeapFree.Request.extent,HeapFree.Request.capacity,e.valid.heap.1,e.valid.heap.2.2.1])
  exact afterQueue e

theorem afterRelease (e : CallBoundary b s q) :
    Stable (Rest s q) (saved s) (released b s q) := by
  apply heap e.valid.proposals (by simp only [Request.extent,HeapFree.Request.extent,HeapFree.Request.capacity,e.valid.heap.2.1,e.valid.heap.2.2.2])
  exact afterRpc e

end Libp2p.StreamFree.ARM64
