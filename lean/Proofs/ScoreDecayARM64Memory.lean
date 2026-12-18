import Proofs.ScoreDecayWords
import Proofs.StreamResetARM64Setup
import Proofs.ScoreDecayARM64Segments
import Models.ScoreDecayARM64Contract
namespace Libp2p.ScoreDecay.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {v w : Store} {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩

theorem loaded (e : Boundary b s q v) (st : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.separate _ hx).1 ⟨j,rfl⟩))


theorem frameWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 16)
    (ha : Contains (frame s+word i) 8 a) : localBytes s a := subrange i h ha

theorem paired (s : State) : Stable (localBytes s) s.mem (pair s) :=
  ((Stable.refl _ _).word (fun _ h => frameWord s 0 (by decide) (by simpa [word,HeapFree.word] using h))).word
    (fun _ h => frameWord s 8 (by decide) h)

def Rest (s : State) (q : Request) := edited s q
theorem allChanges (h : Stable (Rest s q) (pair s) m) : Stable (owned s q) s.mem m :=
  thenWrite (widen (paired s) (fun _ d => .inl d)) (widen h (fun _ d => .inr d))

theorem scratchRead (e : Boundary b s q v) {P : Word → Prop} (h : Stable P m n)
    (subP : ∀ a, P a → scratch s a) (k : Nat) (fit : Fits q k) :
    view s n k = view s m k := by

  apply h.read64
  exact fun j hj hp => e.stackApart _ (subP _ hp) (subrange k fit.2 ⟨⟨j,hj⟩,rfl⟩)

theorem atPair (e : Boundary b s q v) : Snapshot q v (view s (pair s)) :=
  e.fields.change e.valid (scratchRead e (paired s) (fun _ h => h))

theorem stateWrite (e : Boundary b s q v) (st : Stable (Rest s q) (pair s) m)
    (snap : Snapshot q w (view s m)) {j : Job} (slot : Slot q j) :
    let next := Memory.write64 m (ptr s+word j.counter) (decay (w j.counter) (w j.factor) (w 976))
    Stable (Rest s q) (pair s) next ∧ Snapshot q (applyOne decay w j) (view s next) := by
  intro next
  have hc := e.valid.scores (.counter slot)
  constructor
  · exact st.word (fun _ h => ⟨j,slot,h⟩)
  apply snap.update e.valid slot decay
  · exact readWordWrite _ _ _
  intro k hk ne
  have writes : Stable (Contains (ptr s+word j.counter) 8) m next :=
    (Stable.refl _ _).word (fun _ h => h)

  apply writes.read64
  rintro i hi ⟨l,eq⟩
  exact disjoint e.valid hk hc ne _ _ _ hi l.isLt eq

theorem stackKeep (e : Boundary b s q v) (st : Stable (Rest s q) (pair s) m)
    (i : Nat) (hi : i+8 ≤ 16) :
    Memory.read64 m (frame s+word i) = Memory.read64 (pair s) (frame s+word i) := by

  apply st.read64
  rintro k hk ⟨j,h,ha⟩
  exact e.stackApart _ (frameWord s i hi ⟨⟨k,hk⟩,rfl⟩)
    (subrange j.counter (e.valid.scores (.counter h)).2 ha)

theorem preservedPair (e : Boundary b s q v) (st : Stable (Rest s q) (pair s) m) :
    m.read64 (frame s) = s.readReg64 .x29 ∧ m.read64 (frame s+8) = s.readReg64 .lr := by
  have keep := stackKeep e st 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at keep
  constructor
  · rw [keep]
    have h : Stable (Contains (frame s+8) 8)
        (s.mem.write64 (frame s) (s.readReg64 .x29)) (pair s) :=
      (Stable.refl _ _).word (fun _ a => a)
    refine Eq.trans (h.read64 ?_) ?_
    · rintro i hi ⟨⟨k,hk⟩,h⟩
      change frame s + word i = frame s + 8 + word k at h
      unfold word at h; bv_omega
    · exact readWordWrite _ _ _
  · exact (stackKeep e st 8 (by decide)).trans (readWordWrite _ _ _)

end Libp2p.ScoreDecay.ARM64
