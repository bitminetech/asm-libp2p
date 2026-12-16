import Proofs.StreamNewARM64Memory
namespace Libp2p.StreamNew.ARM64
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

theorem apart (v : Valid q) {i j : Nat} (a : i+8 ≤ j) (z : j+8 ≤ q.extent)
    (p y : Word) (h : Contains (p+word i) 8 y) : ¬Contains (p+word j) 8 y := by
  obtain ⟨⟨k,hk⟩,rfl⟩ := h
  rintro ⟨⟨l,hl⟩,eq⟩
  have := v.cap
  change p+word i+word k = p+word j+word l at eq
  unfold word at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_right_inj,←BitVec.ofNat_add,←BitVec.ofNat_add] at eq
  have g := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at g
  omega

theorem beforeRow (e : CallBoundary b s q) (nz : slot q ≠ 0)
    (i : Nat) (hi : i+8 ≤ q.streams.offset) (j : Nat) (hj : j+8 ≤ 368) (x : Word) :
    (m.write64 (ptr s+slot q+word j) x).read64 (ptr s+word i) =
    m.read64 (ptr s+word i) := by
  rw [rowAddress]
  have := (range e.valid nz).1
  exact skipWrite (apart e.valid (by omega) (rowFit e.valid nz hj) _)

theorem slotFixed (e : CallBoundary b s q) (i : Nat) (hi : i+8 ≤ q.streams.offset) :
    (checked s q).read64 (ptr s+word i) = s.mem.read64 (ptr s+word i) := by
  apply reserveKeeps Memory.write64 (fun n => n.read64 (ptr s+word i) = s.mem.read64 (ptr s+word i))
    _ (readFixed e i (by omega) (setupAll s q)) _ _ _ e.valid
  · intro nz
    have h := beforeRow (m:=prepared s q) e nz i hi 0 (by decide) (header q)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h.trans (readFixed e i (by omega) (setupAll s q))
  · intro n m j h _ lim
    rw [tablePayload e.valid] at lim
    exact (beforeRow e n i hi (8*j) (by omega) _).trans h
  · exact fun m h => (skipWrite (fun _ a =>
      e.buffers _ (subrange i (fixed e.valid (by omega)) a))).trans h

end Libp2p.StreamNew.ARM64
