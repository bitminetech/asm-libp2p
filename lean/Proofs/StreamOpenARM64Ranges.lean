import Proofs.StreamOpenARM64Memory
namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



theorem connRange (v : Valid q) : (conn q).toNat + 1680 ≤ q.extent ∧ 2008 ≤ q.extent := by
  have h := v.table.before
  have t := v.table.storage
  have u := v.table.start
  change (conn q).toNat + 1680 ≤ (create q).extent ∧ 2008 ≤ (create q).extent
  have k : (conn q).toNat ≤ (create q).connections + (create q).owner * 1680 :=
    by simp only [conn,StreamNew.conn,StreamNew.word,BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  generalize create q = a at *
  omega

theorem slotRange (v : Valid q) (nz : slot q ≠ 0) : (slot q).toNat + 368 ≤ q.extent := by
  have h := v.table.storage
  rw [AllocSlot.extent, StreamNew.stride v.table] at h
  obtain ⟨ub,ev⟩ := StreamNew.record v.table nz
  change (StreamNew.slot (create q)).toNat + 368 ≤ (create q).extent
  omega

theorem rowEq (x y : Word) (i : Nat) : x+word (y.toNat + i) = x+y+word i := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem connAccess (e : CallBoundary b s q) (i : Nat) (hi : i+8 ≤ 1680) :
    s.mem.canRead (ptr s+conn q+word i) 8 = true ∧ s.mem.canWrite (ptr s+conn q+word i) 8 = true := by
  rw [← rowEq]
  exact e.stateRights _ (by have := connRange e.valid; omega)

theorem connWithin (v : Valid q) (i : Nat) (hi : i+8 ≤ 1680) {x : Word}
    (h : Contains (ptr s+conn q+word i) 8 x) : Contains (ptr s) q.extent x := by
  rw [← rowEq] at h
  exact subrange _ (by have := connRange v; omega) h

theorem slotAccess (e : CallBoundary b s q) (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 368) :
    s.mem.canRead (ptr s+slot q+word i) 8 = true ∧ s.mem.canWrite (ptr s+slot q+word i) 8 = true := by
  rw [← rowEq]
  exact e.stateRights _ (by have := slotRange e.valid nz; omega)

theorem slotWithin (v : Valid q) (nz : slot q ≠ 0) (i : Nat) (hi : i+8 ≤ 368) {x : Word}
    (h : Contains (ptr s+slot q+word i) 8 x) : Contains (ptr s) q.extent x := by
  rw [← rowEq] at h
  exact subrange _ (by have := slotRange v nz; omega) h

theorem initLocal (s : State) (q : Request) : Stable (localBytes s) s.mem (initial s q) :=
  (savedAll s).word (fun _ g => subrange 48 (by decide) g)

theorem initRest (s : State) (q : Request) : Stable (Rest s q) (saved s) (initial s q) :=
  (Stable.refl _ _).word (fun _ g => .inl (by
    exact subrange (n:=8) 0 (by decide) (by simpa [word,HeapFree.word] using g)))

theorem initFlags (e : CallBoundary b s q) :
    Memory.read64 (initial s q) (ptr s+conn q+8) = q.flags := by
  rw [← e.fields.flags]
  exact (initLocal s q).read64 (fun j hj g =>
    e.stackApart _ g (connWithin (s:=s) e.valid 8 (by decide) ⟨⟨j,hj⟩,rfl⟩))

theorem initId (e : CallBoundary b s q) (nq : ¬quic q) :
    Memory.read64 (initial s q) (ptr s+conn q+1488) = q.nextId := by
  rw [← e.fields.id nq]
  exact (initLocal s q).read64 (fun j hj g =>
    e.stackApart _ g (connWithin (s:=s) e.valid 1488 (by decide) ⟨⟨j,hj⟩,rfl⟩))

end Libp2p.StreamOpen.ARM64
