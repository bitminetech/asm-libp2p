import Proofs.OnDialARM64Action
namespace Libp2p.OnDial.ARM64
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

def Tail (s : State) (q : Request) (x : Word) :=
  ∃ j : Nat, 24 ≤ j ∧ j+8 ≤ 1680 ∧ Contains (row (ptr s) q+word j) 8 x

theorem tailState (e : CallBoundary b s q) (nz : offset q ≠ 0) {x : Word} (h : Tail s q x) :
    Contains (ptr s) q.allocation.heap.extent x := by
  obtain ⟨j,_,hj,hj'⟩ := h
  rw [rowAt] at hj'
  exact subrange _ (rowExtent e.valid nz hj) hj'

theorem idTail (q : Request) (s : State) (i : Nat) (hi : i < 48) :
    Tail s q (row (ptr s) q+80+word i) := by
  refine ⟨80+i,by omega,by omega,?_⟩
  rw [show row (ptr s) q+80+word i = row (ptr s) q+word (80+i) by
    simp only [word,BitVec.ofNat_add,BitVec.add_assoc]; rfl]
  exact ⟨⟨0,by decide⟩,by simp [word]⟩

theorem byteStable {P : Word → Prop} (h : Stable P m n) {p : Word} (hp : P p) (v : BitVec 8) :
    Stable P m (Memory.write8 n p v) := by
  refine ⟨fun a => (write8_perm n p a v).trans (h.1 a),
    fun a k ha => PeerEvict.ARM64.writeByteReadable n p v (h.2.1 a k ha),
    fun a k => ?_,fun a ha => (PeerEvict.ARM64.cellByteWrite n p a v
      (fun eq => ha (eq.symm ▸ hp))).trans (h.2.2.2 a ha)⟩
  simpa only [Memory.canWrite,write8_allPerm] using h.2.2.1 a k

theorem writeID (e : CallBoundary b s q) (nz : offset q ≠ 0)
    (h : Stable (Rest s q) (ins s) m) (i : Nat) (hi : i < q.idLen) :
    Stable (Rest s q) (ins s) (Memory.write8 m (row (ptr s) q + 80 + word i) (q.expected i)) := by
  have z := tailState e nz (idTail q s i (Nat.lt_of_lt_of_le hi e.valid.bounded))
  exact byteStable h (.inr (.inr (.inl z))) _

theorem configStable (v : Valid q) (s : State) :
    Stable (Tail s q) m (setup Memory.write64 Memory.write8 (ptr s) q m) := by
  have upd {n : Memory} (h : Stable (Tail s q) m n)
      (j : Nat) (lo : 24 ≤ j) (hj : j+8 ≤ 1680) (w : Word) :
      Stable (Tail s q) m (Memory.write64 n (row (ptr s) q+word j) w) :=
    h.word (fun _ g => ⟨j,lo,hj,g⟩)
  have loop (k : Nat) (hk : k ≤ 48) (n : Memory) (h : Stable (Tail s q) m n) :
      Stable (Tail s q) m (copyID Memory.write8 (ptr s) q k n) := by
    induction k generalizing n with
    | zero => exact h
    | succ k ih => exact ih (by omega) _ (byteStable h (idTail q s k hk) _)
  have u0 := upd (Stable.refl _ _) 24 (by decide) (by decide) q.token
  have u1 := upd u0 32 (by decide) (by decide) q.addr0
  have u2 := upd u1 40 (by decide) (by decide) q.addr1
  have u3 := upd u2 48 (by decide) (by decide) q.addr2
  have u4 := upd u3 56 (by decide) (by decide) q.addr3
  have u5 := upd u4 72 (by decide) (by decide) (word q.idLen)
  exact loop _ v.bounded _ u5

theorem configuredRest (e : CallBoundary b s q) (nz : offset q ≠ 0)
    (st : Stable (Rest s q) (ins s) (allocated b s q)) :
    Stable (Rest s q) (ins s) (configured b s q) :=
  thenWrite st (widen (configStable e.valid s) (fun _ g => by
    have z := tailState e nz g
    exact .inr (.inr (.inl z))))

theorem afterSetup (e : CallBoundary b s q) (nz : offset q ≠ 0) (tcp : q.transport = 0)
    (v : View Memory.read64 (ptr s) (frame s+56) q.allocation (allocated b s q) (word (OnDial.start q))) :
    Memory.read64 (configured b s q) (frame s+56) = offset q ∧
    Memory.read64 (configured b s q) (ptr s+1296) = word (OnDial.start q) ∧
    Memory.read64 (configured b s q) (row (ptr s) q) = header q := by
  have st := configStable (m:=allocated b s q) e.valid s
  have ok : ConnNew.quic q.allocation = 0 := by
    rw [ConnNew.quic,e.valid.outbound,flags,tcp]; rfl
  have prior := v.2 nz ok
  have keep (a : Word) (h : ∀ x, Contains a 8 x → ¬Tail s q x) :
      Memory.read64 (configured b s q) a = Memory.read64 (allocated b s q) a :=
    st.read64 (fun j hj => h _ ⟨⟨j,hj⟩,rfl⟩)
  refine ⟨(keep _ ?_).trans v.1,(keep _ ?_).trans prior.2,(keep _ ?_).trans prior.1⟩
  · exact fun _ g d => e.stackApart _ (.inl (frameWord s 56 (by decide) g)) (tailState e nz d)
  · rintro x g ⟨j,_,hj,t⟩
    have := (rowBounds e.valid nz).1
    rw [rowAt] at t
    exact ConnNew.ARM64.apart e.valid.allocation (i:=1296) (by omega) (rowExtent e.valid nz hj) _ _ g t
  · rintro x g ⟨j,lo,hj,t⟩
    rw [rowAt] at t
    rw [show row (ptr s) q = ptr s + word (offset q).toNat by simp [word,row]] at g
    exact ConnNew.ARM64.apart e.valid.allocation (i:=(offset q).toNat) (by omega)
      (rowExtent e.valid nz hj) _ _ g t

end Libp2p.OnDial.ARM64
