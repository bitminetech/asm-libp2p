import Proofs.YamuxStreamARM64Find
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
theorem skipWrite {a c x : Word} (apart : ∀ y, Contains a 8 y → ¬Contains c 8 y) :
    (m.write64 c x).read64 a = m.read64 a := by
  have h : Stable (Contains c 8) m (m.write64 c x) :=
    (Stable.refl _ _).word (fun _ d => d)
  exact h.read64 (fun i hi => apart _ ⟨⟨i,hi⟩,rfl⟩)

theorem grantStack (e : CallBoundary b s q) (st : Stable (Rest s q) (saved s) m)
    (i : Nat) (hi : i+8 ≤ 80) :
    m.canRead (frame s+word i) 8 = true ∧ m.canWrite (frame s+word i) 8 = true :=
  ⟨(allChanges st).2.1 _ _ (e.stack i hi).1, ((allChanges st).2.2.1 _ _).trans (e.stack i hi).2⟩

theorem localOut (e : CallBoundary b s q) (j : Nat) (hj : j+8 ≤ 80)
    (y : Word) (h : Contains (frame s+word j) 8 y) : ¬Contains (out s) 8 y :=
  (e.stackApart _ (.inl (subrange j hj h))).2

theorem apartFrame {j k : Nat} (hj : j+8 ≤ 80) (hk : k+8 ≤ 80) (h : j+8 ≤ k ∨ k+8 ≤ j)
    (y : Word) (hy : Contains (frame s+word j) 8 y) : ¬Contains (frame s+word k) 8 y := by
  obtain ⟨⟨u,hu⟩,rfl⟩ := hy
  rintro ⟨⟨v,hv⟩,eq⟩
  change frame s+word j+word u = frame s+word k+word v at eq
  unfold word at eq; bv_omega

theorem valueFound (s : State) (q : Request) :
    Memory.read64 (found s q) (out s) = lookup q q.side :=
  readWordWrite _ _ _

theorem sideFound (e : CallBoundary b s q) :
    Memory.read64 (found s q) (frame s+56) = q.side := by
  unfold found initial prepared ticket queried connected
  refine Eq.trans (skipWrite (localOut e 56 (by decide))) ?_
  exact readWordWrite _ _ _

theorem connFound (e : CallBoundary b s q) :
    Memory.read64 (found s q) (frame s+64) = ptr s+conn q := by
  unfold found initial prepared ticket queried connected
  refine Eq.trans (skipWrite (localOut e 64 (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=64) (k:=56) (by decide) (by decide) (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=64) (k:=48) (by decide) (by decide) (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=64) (k:=40) (by decide) (by decide) (by decide))) ?_
  exact readWordWrite _ _ _

theorem wireFound (e : CallBoundary b s q) :
    Memory.read64 (found s q) (frame s+48) = q.stream.wire := by
  unfold found initial prepared ticket queried connected
  refine Eq.trans (skipWrite (localOut e 48 (by decide))) ?_
  refine Eq.trans (skipWrite (apartFrame (s:=s) (j:=48) (k:=56) (by decide) (by decide) (by decide))) ?_
  exact readWordWrite _ _ _

theorem stateFound (e : CallBoundary b s q) (j : Nat) (hj : j+8 ≤ 1680) :
    Memory.read64 (found s q) (ptr s+conn q+word j) = Memory.read64 s.mem (ptr s+conn q+word j) := by
  obtain ⟨lo,hi⟩ := ownerRange e.valid
  have h : (conn q).toNat+j+8 ≤ q.stream.streams.offset := by omega
  rw [show ptr s+conn q+word j = ptr s+word ((conn q).toNat+j) by
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]]
  unfold found initial
  refine Eq.trans (skipWrite (fun y h' => e.buffers y (subrange _ (fixed e.valid h) h'))) ?_
  exact readFixed e _ h (pre4 s q)

end Libp2p.YamuxStream.ARM64
