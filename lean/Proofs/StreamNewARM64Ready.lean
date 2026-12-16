import Proofs.StreamNewARM64Select
namespace Libp2p.StreamNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
theorem rowRest (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 368) (x : Word) :
    Stable (Rest s q) (saved s) (m.write64 (ptr s+slot q+word i) x) :=
  h.word (fun _ a => .inr (.inl (rowWord e.valid nz s i hi a)))

theorem rowGrant (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 368) :
    m.canRead (ptr s+slot q+word i) 8 = true ∧ m.canWrite (ptr s+slot q+word i) 8 = true := by
  rw [rowAddress]
  have g := e.stateRights _ (rowFit e.valid nz hi)
  exact ⟨(allChanges h).2.1 _ _ g.1,((allChanges h).2.2.1 _ _).trans g.2⟩

theorem dataAway (e : CallBoundary b s q) (y : Word) (h : Contains (frame s+40) 8 y) :
    ¬Contains (ptr s) q.extent y ∧ ¬Contains (out s) 8 y :=
  e.stackApart y (frameWord s 40 (by decide) h)

theorem slotStart (e : CallBoundary b s q) :
    Memory.read64 (checked s q) (frame s+40) = word q.streams.offset := by
  have start : Memory.read64 (prepared s q) (frame s+40) = word q.streams.offset := by
    exact (readLater (m:=fields s q) (a:=frame s) 40 56 (by decide) (by decide) 368).trans
      ((readLater (m:=Memory.write64 (saved s) (frame s+40) (word q.table.offset)) (a:=frame s)
          40 48 (by decide) (by decide) (word q.table.heads.length)).trans
        (readWordWrite _ _ _))
  apply reserveKeeps Memory.write64 (fun n => Memory.read64 n (frame s+40) = word q.streams.offset)
    _ start _ _ _ e.valid
  · intro nz
    refine (skipWrite ?_).trans start
    intro y h g
    exact (dataAway e y h).1 (rowWord e.valid nz s 0 (by decide) (by simpa [word] using g))
  · intro nz n k h _ hk
    rw [tablePayload e.valid] at hk
    refine (skipWrite ?_).trans h
    exact fun y d g => (dataAway e y d).1 (rowWord e.valid nz s _ (by omega) g)
  · exact fun _ h => (skipWrite (fun y d => (dataAway e y d).2)).trans h

structure Ready (s : State) (q : Request) (m : Memory) : Prop where
  st : Stable (Rest s q) (saved s) m
  start : Memory.read64 m (frame s+40) = word q.streams.offset
  fixedRead : ∀ i : Nat, i+8 ≤ q.streams.offset →
    Memory.read64 m (ptr s+word i) = Memory.read64 s.mem (ptr s+word i)

theorem ready (e : CallBoundary b s q) : Ready s q (checked s q) :=
  ⟨slotRest e.valid s,slotStart e,slotFixed e⟩

theorem Ready.store (f : Ready s q m) (e : CallBoundary b s q) (nz : slot q ≠ 0)
    (i : Nat) (hi : i+8 ≤ 368) (x : Word) :
    Ready s q (Memory.write64 m (ptr s+slot q+word i) x) :=
  ⟨rowRest e f.st nz i hi x,
    (skipWrite (fun y d g => (dataAway e y d).1 (rowWord e.valid nz s i hi g))).trans f.start,
    fun j hj => (beforeRow e nz j hj i hi x).trans (f.fixedRead j hj)⟩

theorem ownerAddr (s : State) (q : Request) (k : Nat) :
    ptr s + word ((conn q).toNat+k) = ptr s+conn q+word k := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem ownerGrant (e : CallBoundary b s q) (h : Stable (Rest s q) (saved s) m) (k : Nat) (hk : k+8 ≤ 1680) :
    m.canRead (ptr s+conn q+word k) 8 = true ∧ m.canWrite (ptr s+conn q+word k) 8 = true := by
  rw [←ownerAddr]
  have g := e.stateRights ((conn q).toNat+k) (fixed e.valid (by have := ownerRange e.valid; omega))
  exact ⟨(allChanges h).2.1 _ _ g.1,((allChanges h).2.2.1 _ _).trans g.2⟩

theorem Ready.ownerRead (f : Ready s q m) (e : CallBoundary b s q) (k : Nat) (hk : k+8 ≤ 1680) :
    Memory.read64 m (ptr s+conn q+word k) = Memory.read64 s.mem (ptr s+conn q+word k) := by
  rw [←ownerAddr]
  exact f.fixedRead _ (by have := ownerRange e.valid; omega)

end Libp2p.StreamNew.ARM64
