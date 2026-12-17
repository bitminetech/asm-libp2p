import Proofs.HeapAllocX86_64Start
import Proofs.OnDialX86_64Action
namespace Libp2p.OnDial.X86_64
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

def Tail (s : Cpu) (q : Request) (x : Word) :=
  ∃ j : Nat, 24 ≤ j ∧ j+8 ≤ 1680 ∧ Region (row (ptr s) q+word j) 8 x

theorem tailState (e : Boundary r b s q) (nz : offset q ≠ 0) {x : Word} (h : Tail s q x) :
    Region (ptr s) q.allocation.heap.extent x := by
  obtain ⟨j,_,hj,hj'⟩ := h
  rw [rowAt] at hj'
  exact sub _ (rowExtent e.valid nz hj) hj'

theorem idTail (q : Request) (s : Cpu) (i : Nat) (hi : i < 48) :
    Tail s q (row (ptr s) q+80+word i) := by
  refine ⟨80 + i,by omega,by omega,?_⟩
  rw [show row (ptr s) q+80+word i = row (ptr s) q+word (80 + i) by
    simp only [word,BitVec.ofNat_add,BitVec.add_assoc]; rfl]
  exact ⟨0,by decide,by simp [word]⟩

theorem byteStable {P : Word → Prop} (h : Stable P m n) {p : Word} (hp : P p) (v : BitVec 8) :
    Stable P m (Mem.write n p v) := by
  intro a ha
  refine Eq.trans ?_ (h a ha)
  exact Mem.read_write_ne _ _ _ _ (fun eq => ha (eq.symm ▸ hp))

theorem writeID (e : Boundary r b s q) (nz : offset q ≠ 0)
    (h : Stable (Rest s q) (ins s) m) (i : Nat) (hi : i < q.idLen) :
    Stable (Rest s q) (ins s) (Mem.write m (row (ptr s) q + 80 + word i) (q.expected i)) := by
  have z := tailState e nz (idTail q s i (Nat.lt_of_lt_of_le hi e.valid.bounded))
  exact byteStable h (.inr (.inr (.inr (.inl z)))) _

theorem configStable (v : Valid q) (s : Cpu) :
    Stable (Tail s q) m (setup write Mem.write (ptr s) q m) := by
  have upd {n : Mem} (h : Stable (Tail s q) m n)
      (j : Nat) (lo : 24 ≤ j) (hj : j+8 ≤ 1680) (w : Word) :
      Stable (Tail s q) m (write n (row (ptr s) q+word j) w) :=
    h.word (fun _ g => ⟨j,lo,hj,g⟩)
  have loop (k : Nat) (hk : k ≤ 48) (n : Mem) (h : Stable (Tail s q) m n) :
      Stable (Tail s q) m (copyID Mem.write (ptr s) q k n) := by
    induction k generalizing n with
    | zero => exact h
    | succ k ih => exact ih (by omega) _ (byteStable h (idTail q s k hk) _)
  have u0 := upd (self _ _) 24 (by decide) (by decide) q.token
  have u1 := upd u0 32 (by decide) (by decide) q.addr0
  have u2 := upd u1 40 (by decide) (by decide) q.addr1
  have u3 := upd u2 48 (by decide) (by decide) q.addr2
  have u4 := upd u3 56 (by decide) (by decide) q.addr3
  have u5 := upd u4 72 (by decide) (by decide) (word q.idLen)
  exact loop _ v.bounded _ u5

theorem configuredRest (e : Boundary r b s q) (nz : offset q ≠ 0)
    (st : Stable (Rest s q) (ins s) (allocated b s q)) :
    Stable (Rest s q) (ins s) (configured b s q) :=
  chain st (weaken (configStable e.valid s) (fun _ g => by
    have z := tailState e nz g
    exact .inr (.inr (.inr (.inl z)))))

theorem afterSetup (e : Boundary r b s q) (nz : offset q ≠ 0) (tcp : q.transport = 0)
    (v : View read (ptr s) (frame s+48) q.allocation (allocated b s q) (word (OnDial.start q))) :
    read (configured b s q) (frame s+48) = offset q ∧
    read (configured b s q) (ptr s+1296) = word (OnDial.start q) ∧
    read (configured b s q) (row (ptr s) q) = header q := by
  have st := configStable (m:=allocated b s q) e.valid s
  have ok : ConnNew.quic q.allocation = 0 := by
    rw [ConnNew.quic,e.valid.outbound,flags,tcp]; rfl
  have prior := v.2 nz ok
  have keep (a : Word) (h : ∀ x, Region a 8 x → ¬Tail s q x) :
      read (configured b s q) a = read (allocated b s q) a :=
    st.read h
  refine ⟨(keep _ ?_).trans v.1,(keep _ ?_).trans prior.2,(keep _ ?_).trans prior.1⟩
  · exact fun _ g d => e.stackApart _ (.inl (sub 48 (by decide) g)) (tailState e nz d)
  · rintro x g ⟨j,_,hj,t⟩
    have := (rowBounds e.valid nz).1
    rw [rowAt] at t
    exact ConnNew.X86_64.apart e.valid.allocation (i:=1296) (by omega) (rowExtent e.valid nz hj) _ _ g t
  · rintro x g ⟨j,lo,hj,t⟩
    rw [rowAt] at t
    rw [show row (ptr s) q = ptr s + word (offset q).toNat by simp [word,row]] at g
    exact ConnNew.X86_64.apart e.valid.allocation (i:=(offset q).toNat) (by omega)
      (rowExtent e.valid nz hj) _ _ g t

end Libp2p.OnDial.X86_64
