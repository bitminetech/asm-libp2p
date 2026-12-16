import Proofs.ConnNewARM64Select
namespace Libp2p.ConnNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem skipWrite {a c x : Word} (apart : ∀ y, Contains a 8 y → ¬Contains c 8 y) :
    (m.write64 c x).read64 a = m.read64 a := by
  have h : Stable (Contains c 8) m (m.write64 c x) :=
    (Stable.refl _ _).word (fun _ d => d)
  exact h.read64 (fun i hi => apart _ ⟨⟨i,hi⟩,rfl⟩)

theorem apart (v : Valid q) {i j : Nat} (a : i+8 ≤ j) (z : j+8 ≤ q.heap.extent)
    (p y : Word) (h : Contains (p+word i) 8 y) : ¬Contains (p+word j) 8 y := by
  obtain ⟨⟨k,hk⟩,rfl⟩ := h
  rintro ⟨⟨l,hl⟩,eq⟩
  have := v.heap.extent
  change p+word i+word k = p+word j+word l at eq
  unfold word at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_right_inj,←BitVec.ofNat_add,←BitVec.ofNat_add] at eq
  have g := congrArg BitVec.toNat eq
  rw [HeapAlloc.exactWord (by omega),HeapAlloc.exactWord (by omega)] at g
  omega

theorem throughHeap (e : CallBoundary b s q) (a : Word)
    (stack : ∀ y, Contains a 8 y → ¬localBytes s y)
    (state : ∀ i, HeapWord q i → ∀ y, Contains a 8 y → ¬Contains (ptr s+word i) 8 y) :
    (buffer s q m).read64 a = m.read64 a := by
  apply heapKeeps Memory.write64 (fun n => n.read64 a = m.read64 a) e.valid
  · exact fun _ i _ h w => (skipWrite (state i w)).trans h
  · exact (skipWrite (fun _ h g => stack _ h (frameWord s 72 (by decide) g))).trans
      (skipWrite (fun _ h g => stack _ h (frameWord s 64 (by decide) g)))

theorem heapValue (e : CallBoundary b s q) :
    (buffer s q m).read64 (frame s+72) = rx q := by
  apply heapKeeps Memory.write64 (fun n => n.read64 (frame s+72) = rx q) e.valid
  · intro n i x h w
    exact (skipWrite (fun _ a g => (e.stackApart _ (frameWord s 72 (by decide) a)).1
      (subrange i w.1.2 g))).trans h
  · exact readWordWrite _ _ _

theorem heapSlot (e : CallBoundary b s q) :
    (buffer s q (checked s q)).read64 (out s) = slot q := by
  refine (throughHeap e _ ?_ ?_).trans (checkedValue s q)
  · exact fun _ a g => (e.stackApart _ g).2 a
  · exact fun i h _ a g => e.buffers _ (subrange i h.1.2 g) a

theorem heapHeader (e : CallBoundary b s q) (nz : slot q ≠ 0) :
    (buffer s q (checked s q)).read64 (ptr s+slot q) = header q := by
  have inRow : ∀ a, Contains (ptr s+slot q) 8 a → Contains (ptr s) q.heap.extent a :=
    fun _ h => rowWord e.valid nz s 0 (by decide) (by simpa [word] using h)
  have row := range e.valid (inside nz)
  have base : ptr s+slot q = ptr s+word (slot q).toNat := by simp [word]
  refine (throughHeap e _ (fun _ a g => (e.stackApart _ g).1 (inRow _ a)) ?_).trans ?_
  · intro i w a g h
    rw [base] at g
    rcases w.2 with w1|w1
    · exact apart e.valid (i:=i) (j:=(slot q).toNat) (by omega)
        (by simpa using rowFit e.valid nz (i:=0) (by decide)) _ _ h g
    · exact apart e.valid (i:=(slot q).toNat) (by omega) w.1.2 _ _ g h
  apply reserveHead Memory.write64 Memory.read64 _ nz (readWordWrite _ _)
  · intro n i lo hi
    rw [e.valid.layout] at hi
    apply skipWrite
    rw [rowAddress,base]
    exact apart e.valid (by omega) (rowFit e.valid nz (by omega)) _
  · exact fun n => skipWrite (fun _ h => e.buffers _ (inRow _ h))

theorem beforeRow (e : CallBoundary b s q) (nz : slot q ≠ 0)
    (i : Nat) (hi : i+8 ≤ 1592) (j : Nat) (hj : j+8 ≤ 1680) (x : Word) :
    (m.write64 (ptr s+slot q+word j) x).read64 (ptr s+word i) =
    m.read64 (ptr s+word i) := by
  rw [rowAddress]
  have := (range e.valid (inside nz)).1
  exact skipWrite (apart e.valid (by omega) (rowFit e.valid nz hj) _)

theorem slotFixed (e : CallBoundary b s q) (i : Nat) (hi : i+8 ≤ 1592) :
    (checked s q).read64 (ptr s+word i) = s.mem.read64 (ptr s+word i) := by
  apply reserveKeeps Memory.write64 (fun n => n.read64 (ptr s+word i) = s.mem.read64 (ptr s+word i))
    _ (readFixed e i (by omega) (setupAll s q)) _ _ _ e.valid
  · intro nz
    have h := beforeRow (m:=prepared s q) e nz i hi 0 (by decide) (header q)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h.trans (readFixed e i (by omega) (setupAll s q))
  · intro n m j h _ lim
    rw [e.valid.layout] at lim
    exact (beforeRow e n i hi (8*j) (by omega) _).trans h
  · exact fun m h => (skipWrite (fun _ a =>
      e.buffers _ (subrange i (fixed e.valid (by omega)) a))).trans h

theorem heapFixed (e : CallBoundary b s q) (i : Nat) (hi : i+8 ≤ 1592) :
    (buffer s q (checked s q)).read64 (ptr s+word i) = s.mem.read64 (ptr s+word i) := by
  refine (throughHeap e _ ?_ ?_).trans (slotFixed e i hi)
  · exact fun _ a g => (e.stackApart _ g).1 (subrange i (fixed e.valid (by omega)) a)
  · intro j w
    have := e.valid.heap.start
    have := w.2
    exact apart e.valid (by omega) w.1.2 _

end Libp2p.ConnNew.ARM64
