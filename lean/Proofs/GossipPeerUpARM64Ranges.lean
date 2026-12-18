import Proofs.GossipPeerUpARM64Memory
namespace Libp2p.GossipPeerUp.ARM64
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



theorem peerRange (v : Valid q) : (peer q).toNat + 184 ≤ q.extent ∧ 2008 ≤ q.extent := by
  obtain ⟨_,lo,inside⟩ := v.size
  have h := v.peer
  have t : (peer q).toNat ≤ q.peers + q.index * 184 := by
    simp only [peer,word,BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  omega

theorem peerEq (q : Request) : word q.peers + word q.index * 184 = peer q := by
  simp [word,peer,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem connEq (q : Request) :
    word q.stream.table.connections + word q.stream.table.owner * 1680 = conn q := by
  simp [word,conn,StreamOpen.conn,StreamOpen.create,StreamNew.conn,StreamNew.word,
    BitVec.ofNat_add,BitVec.ofNat_mul]

theorem bytesEq (q : Request) : word q.width * 48 = word (bytes q) := by
  simp [word,bytes,DwRing.recordSize,BitVec.ofNat_mul]

theorem rowEq (x y : Word) (i : Nat) : x+word (y.toNat + i) = x+y+word i := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem peerAccess (e : CallBoundary b s q) (i : Nat) (hi : i+8 ≤ 184) :
    s.mem.canRead (ptr s+peer q+word i) 8 = true ∧ s.mem.canWrite (ptr s+peer q+word i) 8 = true := by
  rw [← rowEq]
  exact e.stateRights _ (by have := peerRange e.valid; omega)

theorem peerWithin (v : Valid q) (i : Nat) (hi : i+8 ≤ 184) {x : Word}
    (h : Contains (ptr s+peer q+word i) 8 x) : Contains (ptr s) q.extent x := by
  rw [← rowEq] at h
  exact subrange _ (by have := peerRange v; omega) h

theorem initIndex (e : CallBoundary b s q) :
    Memory.read64 (inputs s) (arg s) = word q.index := by
  rw [← e.fields.index]
  have st : Stable (owned s q) s.mem (inputs s) :=
    widen (inputsAll s) (fun _ h => .inl h)
  exact st.read64 (fun j hj g => (e.separate _ g).2.1 ⟨⟨j,hj⟩,rfl⟩)
theorem initPeers (e : CallBoundary b s q) : Memory.read64 (inputs s) (ptr s+1328) = word q.peers :=
  (readFixed e 1328 (by have := peerRange e.valid; omega) (inputsAll s)).trans e.fields.peers

theorem resetOne (e : CallBoundary b s q) : Stable (Rest s q) (saved s q)
    (Memory.write64 (saved s q) (ptr s+peer q+168) 0) :=
  Stable.word (Stable.refl (Rest s q) (saved s q)) (p:=ptr s+peer q+168) (v:=0)
    (fun _ h => .inr (.inl (peerWithin (s:=s) e.valid 168 (by decide) h)) )

theorem resetBoth (e : CallBoundary b s q) : Stable (Rest s q) (saved s q) (lookupMem s q) :=
  (resetOne e).word (p:=ptr s+peer q+176) (v:=0)
    (fun _ h => .inr (.inl (peerWithin (s:=s) e.valid 176 (by decide) h)) )

end Libp2p.GossipPeerUp.ARM64
