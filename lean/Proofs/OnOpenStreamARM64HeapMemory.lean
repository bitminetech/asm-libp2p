import Proofs.OnOpenStreamARM64BeforeAlloc
namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem readDisjoint {a : Word} (i j : Nat) (hi : i+8 ≤ j ∨ j+8 ≤ i) (hj : i+8 ≤ 2^64) (hk : j+8 ≤ 2^64) (v : Word) :
    (m.write64 (a+word j) v).read64 (a+word i) = m.read64 (a+word i) := by
  have change : Stable (Contains (a+word j) 8) m (m.write64 (a+word j) v) :=
    (Stable.refl _ _).word (fun _ w => w)
  apply change.read64
  rintro k hk ⟨⟨l,hl⟩,eq⟩
  change a+word i+word k = a+word j+word l at eq
  unfold word at eq; bv_omega

theorem preparedSafe (b : Word) (s : State) (q : Request) :
    Stable (Rest s q) (spilled s) (allocMem b s q) := by
  have reason := packet (connectedSafe b s q) 4 0 (by decide)
  have count := packet reason (word q.count) 24 (by decide)
  have size := packet count (word (bytes q)) 40 (by decide)
  exact size

def heapWrites (s : State) (q : Request) (x : Word) :=
  Contains (frame s+56) 8 x ∨ Contains (ptr s) q.extent x

theorem heapEffect (a : Memory) (s : State) (v : HeapAlloc.Valid q.heap) :
    Stable (heapWrites s q) a (HeapAlloc.expected Memory.write64 (ptr s) (frame s+56) q.heap a) := by
  have rest (xs : List HeapAlloc.Edit) (h : StateOnly q.heap xs) (m : Memory)
      (st : Stable (heapWrites s q) a m) :
      Stable (heapWrites s q) a (HeapAlloc.applyEdits Memory.write64 (ptr s) (frame s+56) m xs) := by
    induction xs generalizing m with
    | nil => exact st
    | cons x xs ih =>
      obtain ⟨j,eq,slot⟩ := h x (.head _)
      change Stable _ _ (HeapAlloc.applyEdits Memory.write64 (ptr s) (frame s+56)
        (Memory.write64 m (x.1.elim (frame s+56) (fun j => ptr s+word j)) x.2) xs)
      rw [eq]
      apply ih (fun _ he => h _ (.tail _ he))
      exact st.word (p:=ptr s+word j) (v:=x.2) (fun _ g => .inr (subrange j slot.2 g))
  obtain ⟨tail,eq,h⟩ := allocationPlan v
  unfold HeapAlloc.expected
  rw [eq]
  exact rest tail h (Memory.write64 a (frame s+56) (allocation q))
    ((Stable.refl _ _).word (p:=frame s+56) (v:=allocation q) (fun _ g => .inl g))

theorem heapStable (b : Word) (s : State) (v : HeapAlloc.Valid q.heap) :
    Stable (heapWrites s q) (allocMem b s q) (allocate b s q) :=
  heapEffect (allocMem b s q) s v

theorem allocatedSafe (e : CallBoundary b s q) (ok : online q) :
    Stable (Rest s q) (spilled s) (allocate b s q) := by
  apply thenWrite (preparedSafe b s q)
  apply widen (heapStable b s (e.valid.heap ok))
  rintro x (h|h)
  · left
    apply subrange (n:=8) 16 (by decide)
    simpa [word,BitVec.add_assoc] using h
  · exact .inr (.inl h)

theorem allocatedRead (e : CallBoundary b s q) (ok : online q) :
    Memory.read64 (allocate b s q) (frame s+56) = allocation q := by
  apply allocationRead (e.valid.heap ok) (allocMem b s q) (ptr s) (frame s+56) Memory.write64 Memory.read64
  · exact fun m x => readWordWrite m _ x
  intro m j hj v
  have st : Stable (Contains (ptr s) q.extent) m (Memory.write64 m (ptr s+word j) v) :=
    (Stable.refl _ _).word (p:=ptr s+word j) (v:=v) (fun _ g => subrange j hj.2 g)
  apply st.read64
  intro k hk
  exact e.stackApart _ (frameWord s 56 (by decide) ⟨⟨k,hk⟩,rfl⟩)

theorem heapKeeps (e : CallBoundary b s q) (ok : online q)
    (i : Nat) (h : i+8 ≤ 56 ∨ 64 ≤ i) (hi : i+8 ≤ 128) :
    Memory.read64 (allocate b s q) (frame s+word i) = Memory.read64 (allocMem b s q) (frame s+word i) := by
  have st := heapStable b s (e.valid.heap ok)
  apply st.read64
  intro k hk
  rintro (⟨⟨l,hl⟩,eq⟩|g)
  · change frame s + word i + word k = frame s+56+word l at eq
    unfold word at eq; bv_omega
  · exact e.stackApart _ (frameWord s i hi ⟨⟨k,hk⟩,rfl⟩) g

end Libp2p.OnOpenStream.ARM64
