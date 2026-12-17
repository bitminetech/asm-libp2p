import Proofs.SeenAddARM64Work
namespace Libp2p.SeenAdd.ARM64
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

theorem headerRead (e : CallBoundary b s q) (h : Plan b s q m) (i : Nat) (hi : i+8 ≤ 2008) :
    Memory.read64 m (ptr s+word i) = Memory.read64 (origin b s q) (ptr s+word i) := by
  have low := e.valid.header
  have fit := e.valid.layout.extentFits
  apply Stable.read64 h
  intro j hj g
  have byte : Contains (ptr s) q.extent (ptr s+word i+word j) :=
    subrange i (by omega : i+8 ≤ q.extent) ⟨⟨j,hj⟩,rfl⟩
  rcases g with o|⟨k,hk,lim,eq⟩
  · exact e.outputApart _ (.inr byte) o
  · change ptr s+word i+word j = ptr s+word k at eq
    unfold word at eq
    bv_omega

theorem headerInitial (e : CallBoundary b s q) (st : Stable (scratch s) s.mem m)
    (i : Nat) (hi : i+8 ≤ 2008) :
    Memory.read64 m (ptr s+word i) = Memory.read64 s.mem (ptr s+word i) := by
  have low := e.valid.header
  apply st.read64
  exact fun j hj g => e.stackApart _ g (subrange i (by omega : i+8 ≤ q.extent) ⟨⟨j,hj⟩,rfl⟩)

theorem Plan.header (h : Plan b s q m) (e : CallBoundary b s q) (i : Nat) (hi : i+8 ≤ 1536) :
    Memory.read64 m (ptr s+word i) = Memory.read64 s.mem (ptr s+word i) := by
  rw [headerRead e h i (by omega),origin]
  have st : Stable (scratch s) s.mem (ins s) := insAll s
  split
  · refine Eq.trans ?_ (headerInitial e (m:=ins s) st i (by omega))
    have ch : Stable (Contains (ptr s+1536) 8) (ins s)
        (Memory.write64 (ins s) (ptr s+1536) (word (q.used-1))) :=
      (Stable.refl _ _).word (fun _ a => a)
    apply ch.read64
    rintro j hj ⟨⟨k,hk⟩,eq⟩
    change ptr s+word i+word j = ptr s+1536+word k at eq
    unfold word at eq
    bv_omega
  · exact headerInitial e st i (by omega)

theorem Plan.count (h : Plan b s q m) (e : CallBoundary b s q) :
    Memory.read64 m (ptr s+1536) = word (remaining q) := by
  have moved := headerRead e h 1536 (by decide)
  refine moved.trans ?_
  unfold origin remaining
  split
  · exact readWordWrite _ _ _
  · exact (headerInitial e (insAll s) 1536 (by decide)).trans e.fields.used

theorem Plan.record (h : Plan b s q m) (e : CallBoundary b s q) (k : Nat) (hk : k+8 ≤ 96) (v : Word) :
    Plan b s q (Memory.write64 m (row (ptr s) q+word k) v) := by
  have fit := e.valid.rowFit
  apply Stable.word h
  exact fun _ g => high (q.head*96+q.entries+k) (by omega) (by omega)
    (by simp only [rowOffset,word,BitVec.ofNat_add,BitVec.add_assoc]) g

end Libp2p.SeenAdd.ARM64
