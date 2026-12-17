import Proofs.HeapAllocX86_64Start
import Proofs.OnAcceptedX86_64Action
namespace Libp2p.OnAccepted.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)





theorem rowExtent (v : Valid q) (nz : offset q ≠ 0) {j : Nat} (lim : j+8 ≤ 1680) :
    (offset q).toNat+j+8 ≤ q.allocation.heap.extent := by
  have := (rowBounds v nz).2
  unfold HeapAlloc.Request.extent
  omega

theorem rowAt (p : Word) (q : Request) (j : Nat) :
    row p q + word j = p + word ((offset q).toNat+j) := by
  simp [row,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem rowRights (e : Boundary r b s q) (nz : offset q ≠ 0)
    (j : Nat) (hj : j+8 ≤ 1680) :
    r.read (row (ptr s) q+word j) 8 ∧ r.write (row (ptr s) q+word j) 8 := by
  rw [rowAt]
  exact e.stateRights _ (rowExtent e.valid nz hj)

theorem writeRow (e : Boundary r b s q) (nz : offset q ≠ 0)
    (h : Stable (Rest s q) (ins s) m) (j : Nat) (hj : j+8 ≤ 1680) (v : Word) :
    Stable (Rest s q) (ins s) (write m (row (ptr s) q+word j) v) := by
  apply h.word
  intro x g
  rw [rowAt] at g
  have z := sub _ (rowExtent e.valid nz hj) g
  exact .inr (.inr (.inr (.inl z)))

theorem configStable (e : Boundary r b s q) (nz : offset q ≠ 0) :
    Stable (Region (ptr s) q.allocation.heap.extent) m (setup write (ptr s) q m) := by
  have upd {n : Mem} (h : Stable (Region (ptr s) q.allocation.heap.extent) m n)
      (j : Nat) (hj : j+8 ≤ 1680) (v : Word) :
      Stable (Region (ptr s) q.allocation.heap.extent) m (write n (row (ptr s) q+word j) v) := by
    apply h.word
    intro x g
    rw [rowAt] at g
    exact sub _ (rowExtent e.valid nz hj) g
  have u0 := upd (self _ _) 32 (by decide) q.addr0
  have u1 := upd u0 40 (by decide) q.addr1
  have u2 := upd u1 48 (by decide) q.addr2
  have u3 := upd u2 56 (by decide) q.addr3
  have u4 := upd u3 0 (by decide) (security q)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at u4
  exact u4

theorem configuredRest (e : Boundary r b s q) (nz : offset q ≠ 0)
    (st : Stable (Rest s q) (ins s) (allocated b s q)) :
    Stable (Rest s q) (ins s) (configured b s q) :=
  chain st (weaken (configStable e nz) (fun _ z => .inr (.inr (.inr (.inl z)))))

theorem afterSetup (e : Boundary r b s q) (nz : offset q ≠ 0)
    (v : View read (ptr s) (frame s+48) q.allocation (allocated b s q) (word (OnAccepted.start q))) :
    read (configured b s q) (frame s+48) = offset q ∧
    read (configured b s q) (ptr s+1296) = word (OnAccepted.start q) := by
  constructor
  · refine Eq.trans ?_ v.1
    have st := configStable (m:=allocated b s q) e nz

    exact st.read (fun _ g => e.stackApart _ (.inl (sub 48 (by decide) g)))

  refine Eq.trans ?_ (v.2 nz).2
  have pos := (rowBounds e.valid nz).1
  have away (j : Nat) (hj : j+8 ≤ 1680) :
      ∀ a, Region (ptr s+1296) 8 a → ¬Region (row (ptr s) q+word j) 8 a := by
    rw [rowAt]
    exact ConnNew.X86_64.apart e.valid.allocation (i:=1296) (by omega) (rowExtent e.valid nz hj) _
  have skip {a d v : Word} {n : Mem} (h : ∀ y, Region a 8 y → ¬Region d 8 y) :
      read (write n d v) a = read n a := ConnNew.X86_64.skipWrite h
  have skip0 := away 0 (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at skip0
  unfold configured setup
  dsimp only
  refine Eq.trans (skip skip0) ?_
  refine Eq.trans (skip (away 56 (by decide))) ?_
  refine Eq.trans (skip (away 48 (by decide))) ?_
  refine Eq.trans (skip (away 40 (by decide))) ?_
  exact skip (away 32 (by decide))

def addressed (s : Cpu) (q : Request) (m : Mem) :=
  let a := row (ptr s) q
  let n := write m (a+32) q.addr0
  let n := write n (a+40) q.addr1
  let n := write n (a+48) q.addr2
  write n (a+56) q.addr3

theorem priorHeader (s : Cpu) (q : Request) (m : Mem) :
    read (addressed s q m) (row (ptr s) q) = read m (row (ptr s) q) := by
  have later (j : Nat) (hj : 8 ≤ j) (lim : j ≤ 72) (n : Mem) (v : Word) :
      read (write n (row (ptr s) q+word j) v) (row (ptr s) q) =
      read n (row (ptr s) q) := by
    simpa [word] using readLater (a:=row (ptr s) q) (m:=n) 0 j hj lim v
  unfold addressed
  dsimp only
  refine Eq.trans (later 56 (by decide) (by decide) _ _) ?_
  refine Eq.trans (later 48 (by decide) (by decide) _ _) ?_
  refine Eq.trans (later 40 (by decide) (by decide) _ _) ?_
  exact later 32 (by decide) (by decide) _ _

end Libp2p.OnAccepted.X86_64
