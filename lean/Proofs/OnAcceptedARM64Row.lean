import Proofs.OnAcceptedARM64Action
namespace Libp2p.OnAccepted.ARM64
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




theorem rowExtent (v : Valid q) (nz : offset q ≠ 0) {j : Nat} (lim : j+8 ≤ 1680) :
    (offset q).toNat+j+8 ≤ q.allocation.heap.extent := by
  have := (rowBounds v nz).2
  unfold HeapAlloc.Request.extent
  omega

theorem rowAt (p : Word) (q : Request) (j : Nat) :
    row p q + word j = p + word ((offset q).toNat+j) := by
  simp [row,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem rowRights (e : CallBoundary b s q) (nz : offset q ≠ 0)
    (j : Nat) (hj : j+8 ≤ 1680) :
    s.mem.canRead (row (ptr s) q+word j) 8 = true ∧ s.mem.canWrite (row (ptr s) q+word j) 8 = true := by
  rw [rowAt]
  exact e.stateRights _ (rowExtent e.valid nz hj)

theorem writeRow (e : CallBoundary b s q) (nz : offset q ≠ 0)
    (h : Stable (Rest s q) (ins s) m) (j : Nat) (hj : j+8 ≤ 1680) (v : Word) :
    Stable (Rest s q) (ins s) (Memory.write64 m (row (ptr s) q+word j) v) := by
  apply h.word
  intro x g
  rw [rowAt] at g
  have z := subrange _ (rowExtent e.valid nz hj) g
  exact .inr (.inr (.inl z))

theorem configStable (e : CallBoundary b s q) (nz : offset q ≠ 0) :
    Stable (Contains (ptr s) q.allocation.heap.extent) m (setup Memory.write64 (ptr s) q m) := by
  have upd {n : Memory} (h : Stable (Contains (ptr s) q.allocation.heap.extent) m n)
      (j : Nat) (hj : j+8 ≤ 1680) (v : Word) :
      Stable (Contains (ptr s) q.allocation.heap.extent) m (Memory.write64 n (row (ptr s) q+word j) v) := by
    apply h.word
    intro x g
    rw [rowAt] at g
    exact subrange _ (rowExtent e.valid nz hj) g
  have u0 := upd (Stable.refl _ _) 32 (by decide) q.addr0
  have u1 := upd u0 40 (by decide) q.addr1
  have u2 := upd u1 48 (by decide) q.addr2
  have u3 := upd u2 56 (by decide) q.addr3
  have u4 := upd u3 0 (by decide) (security q)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at u4
  exact u4

theorem configuredRest (e : CallBoundary b s q) (nz : offset q ≠ 0)
    (st : Stable (Rest s q) (ins s) (allocated b s q)) :
    Stable (Rest s q) (ins s) (configured b s q) :=
  thenWrite st (widen (configStable e nz) (fun _ z => .inr (.inr (.inl z))))

theorem afterSetup (e : CallBoundary b s q) (nz : offset q ≠ 0)
    (v : View Memory.read64 (ptr s) (frame s+56) q.allocation (allocated b s q) (word (OnAccepted.start q))) :
    Memory.read64 (configured b s q) (frame s+56) = offset q ∧
    Memory.read64 (configured b s q) (ptr s+1296) = word (OnAccepted.start q) := by
  constructor
  · refine Eq.trans ?_ v.1
    have st := configStable (m:=allocated b s q) e nz

    exact st.read64 (fun j hj => e.stackApart _ (.inl (frameWord s 56 (by decide) ⟨⟨j,hj⟩,rfl⟩)))

  refine Eq.trans ?_ (v.2 nz).2
  have pos := (rowBounds e.valid nz).1
  have away (j : Nat) (hj : j+8 ≤ 1680) :
      ∀ a, Contains (ptr s+1296) 8 a → ¬Contains (row (ptr s) q+word j) 8 a := by
    rw [rowAt]
    exact ConnNew.ARM64.apart e.valid.allocation (i:=1296) (by omega) (rowExtent e.valid nz hj) _
  have skip := away 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at skip
  unfold configured setup
  dsimp only
  refine Eq.trans (ConnNew.ARM64.skipWrite skip) ?_
  refine Eq.trans (ConnNew.ARM64.skipWrite (away 56 (by decide))) ?_
  refine Eq.trans (ConnNew.ARM64.skipWrite (away 48 (by decide))) ?_
  refine Eq.trans (ConnNew.ARM64.skipWrite (away 40 (by decide))) ?_
  exact ConnNew.ARM64.skipWrite (away 32 (by decide))

def addressed (s : State) (q : Request) (m : Memory) :=
  let a := row (ptr s) q
  let n := Memory.write64 m (a+32) q.addr0
  let n := Memory.write64 n (a+40) q.addr1
  let n := Memory.write64 n (a+48) q.addr2
  Memory.write64 n (a+56) q.addr3

theorem priorHeader (s : State) (q : Request) (m : Memory) :
    Memory.read64 (addressed s q m) (row (ptr s) q) = Memory.read64 m (row (ptr s) q) := by
  have later (j : Nat) (hj : 8 ≤ j) (lim : j ≤ 72) (n : Memory) (v : Word) :
      Memory.read64 (Memory.write64 n (row (ptr s) q+word j) v) (row (ptr s) q) =
      Memory.read64 n (row (ptr s) q) := by
    simpa [word] using readLater (a:=row (ptr s) q) (m:=n) 0 j hj lim v
  unfold addressed
  dsimp only
  refine Eq.trans (later 56 (by decide) (by decide) _ _) ?_
  refine Eq.trans (later 48 (by decide) (by decide) _ _) ?_
  refine Eq.trans (later 40 (by decide) (by decide) _ _) ?_
  exact later 32 (by decide) (by decide) _ _

end Libp2p.OnAccepted.ARM64
