import Proofs.StreamNewX86_64Select
namespace Libp2p.StreamNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem rowRest (e : Boundary r b s q) (h : Stable (Rest s q) (saved s) m)
    (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 368) (x : Word) :
    Stable (Rest s q) (saved s) (write m (ptr s+slot q+word i) x) :=
  wrote h (fun _ a => .inr (.inr (.inl (rowWord e.valid nz s i hi a))))

theorem rowGrant (e : Boundary r b s q) (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 368) :
    r.read (ptr s+slot q+word i) 8 ∧ r.write (ptr s+slot q+word i) 8 := by
  rw [rowAddress]
  exact e.stateRights _ (rowFit e.valid nz hi)

theorem dataAway (e : Boundary r b s q) (y : Word) (h : Region (frame s+24) 8 y) :
    ¬Region (ptr s) q.extent y ∧ ¬Region (out s) 8 y :=
  e.stackApart y (.inl (sub 24 (by decide) h))

theorem slotStart (e : Boundary r b s q) :
    read (checked b s q) (frame s+24) = word q.streams.offset := by
  have start : read (prepared s q) (frame s+24) = word q.streams.offset := by
    exact (readLater (m:=fields s q) (a:=frame s) 24 40 (by decide) (by decide) 368).trans
      ((readLater (m:=write (saved s) (frame s+24) (word q.table.offset)) (a:=frame s)
          24 32 (by decide) (by decide) (word q.table.heads.length)).trans
        (stored _ _ _))
  have base : read (write (prepared s q) (link s) (b+88)) (frame s+24) = word q.streams.offset := by
    refine (skipWrite ?_).trans start
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    unfold link at eq
    bv_omega
  apply reserveKeeps write (fun n => read n (frame s+24) = word q.streams.offset)
    _ base _ _ _ e.valid
  · intro nz
    refine (skipWrite ?_).trans base
    intro y h g
    exact (dataAway e y h).1 (rowWord e.valid nz s 0 (by decide) (by simpa [word] using g))
  · intro nz n k h _ hk
    rw [tablePayload e.valid] at hk
    refine (skipWrite ?_).trans h
    exact fun y d g => (dataAway e y d).1 (rowWord e.valid nz s _ (by omega) g)
  · exact fun _ h => (skipWrite (fun y d => (dataAway e y d).2)).trans h

structure Ready (s : Cpu) (q : Request) (m : Mem) : Prop where
  st : Stable (Rest s q) (saved s) m
  start : read m (frame s+24) = word q.streams.offset
  fixedRead : ∀ i : Nat, i+8 ≤ q.streams.offset →
    read m (ptr s+word i) = read s.mem (ptr s+word i)

theorem ready (e : Boundary r b s q) : Ready s q (checked b s q) :=
  ⟨slotRest e.valid b s,slotStart e,slotFixed e⟩

theorem Ready.store (f : Ready s q m) (e : Boundary r b s q) (nz : slot q ≠ 0)
    (i : Nat) (hi : i+8 ≤ 368) (x : Word) :
    Ready s q (write m (ptr s+slot q+word i) x) :=
  ⟨rowRest e f.st nz i hi x,
    (skipWrite (fun y d g => (dataAway e y d).1 (rowWord e.valid nz s i hi g))).trans f.start,
    fun j hj => (beforeRow e nz j hj i hi x).trans (f.fixedRead j hj)⟩

theorem ownerAddr (s : Cpu) (q : Request) (k : Nat) :
    ptr s + word ((conn q).toNat+k) = ptr s+conn q+word k := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem ownerGrant (e : Boundary r b s q) (k : Nat) (hk : k+8 ≤ 1680) :
    r.read (ptr s+conn q+word k) 8 ∧ r.write (ptr s+conn q+word k) 8 := by
  rw [←ownerAddr]
  have g := e.stateRights ((conn q).toNat+k) (fixed e.valid (by have := ownerRange e.valid; omega))
  exact g

theorem Ready.ownerRead (f : Ready s q m) (e : Boundary r b s q) (k : Nat) (hk : k+8 ≤ 1680) :
    read m (ptr s+conn q+word k) = read s.mem (ptr s+conn q+word k) := by
  rw [←ownerAddr]
  exact f.fixedRead _ (by have := ownerRange e.valid; omega)

end Libp2p.StreamNew.X86_64
