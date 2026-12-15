import Proofs.McDropTailARM64Free
namespace Libp2p.McDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



theorem stableHeap (p : Word) (q : Request) (m : Memory) :
    Stable (HeapByte p q) m (HeapFree.expected Memory.write64 p q.heap m) := by
  unfold HeapFree.expected HeapFree.applyEdits
  generalize eq : HeapFree.reference q.heap = xs
  have cover : ∀ x ∈ xs, x ∈ HeapFree.reference q.heap := by rw [eq]; simp
  clear eq
  suffices aux : ∀ n, Stable (HeapByte p q) m n →
      Stable (HeapByte p q) m (xs.foldl (fun s x => Memory.write64 s (p+word x.1) x.2) n) from aux m (self _ _)
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro n h
    apply ih (fun x hx => cover x (List.mem_cons_of_mem _ hx))
    exact wordStable h (fun a ha => ⟨x,cover x (by simp),ha⟩)

theorem stackKeep (e : CallBoundary b s q) {i : Nat} (hi : i+8 ≤ 32) :
    (postFree b s q).read64 (frame s + word i) =
      (spill s (saved s)).read64 (frame s + word i) := by
  apply keep (stableHeap _ _ _)
  intro j hj hit
  have inside : localBytes s (frame s+word i+word j) :=
    ⟨⟨i+j,by omega⟩,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  exact (e.stackApart _ inside).1 (.inl hit)

theorem stackWords (e : CallBoundary b s q) :
    (postFree b s q).read64 (frame s+16) = ptr s ∧
    (postFree b s q).read64 (frame s+24) = arg s := by
  constructor
  · refine (stackKeep e (i:=16) (by decide)).trans ?_
    exact (readApart _ _ 16 24 (by decide) (by decide) _).trans (readWordWrite _ _ _)
  · exact (stackKeep e (i:=24) (by decide)).trans (readWordWrite _ _ _)

theorem stackFinish (e : CallBoundary b s q) {n : Memory}
    (same : ∀ a, localBytes s a → n.cells a = (postPush b s q).cells a) :
    n.read64 (frame s) = s.readReg64 .x29 ∧ n.read64 (frame s+8) = s.readReg64 .lr := by
  have law : Stable (Changed (ptr s) q) (postFree b s q) (postPush b s q) := by
    apply wordStable
    · apply wordStable (self _ _) (fun _ x => .inr (.inl x))
    · exact fun _ x => .inr (.inr x)
  have original (i : Nat) (hi : i ≤ 8) :
      n.read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
    have inside (j : Nat) (hj : j < 8) : localBytes s (frame s+word i+word j) :=
      ⟨⟨i+j,by omega⟩,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    have after : n.read64 (frame s+word i) = (postPush b s q).read64 (frame s+word i) := by
      have c (j : Nat) (hj : j < 8) := same _ (inside j hj)
      have c0 := c 0 (by decide)
      have c1 := c 1 (by decide)
      have c2 := c 2 (by decide)
      have c3 := c 3 (by decide)
      have c4 := c 4 (by decide)
      have c5 := c 5 (by decide)
      have c6 := c 6 (by decide)
      have c7 := c 7 (by decide)
      simp [word,BitVec.add_assoc] at c0 c1 c2 c3 c4 c5 c6 c7
      simp [Memory.read64,Memory.read8,word,BitVec.add_assoc,c0,c1,c2,c3,c4,c5,c6,c7]
    refine after.trans ((keep law (fun j hj => (e.stackApart _ (inside j hj)).1)).trans ?_)
    refine (stackKeep e (i:=i) (by omega)).trans ?_
    exact (readApart _ _ i 24 (by omega) (by decide) _).trans
      (readApart _ _ i 16 (by omega) (by decide) _)
  exact ⟨(by simpa [word] using original 0 (by decide) : n.read64 (frame s) =
    (saved s).read64 (frame s)).trans (restore s).1,(original 8 (by decide)).trans (restore s).2⟩

end Libp2p.McDropTail.ARM64
