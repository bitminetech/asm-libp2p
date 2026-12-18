import Proofs.OnOpenStreamARM64Slots
namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem jobRead (e : CallBoundary b s q) (ok : online q)
    (p : ptr u = frame s+72) (mem : u.mem = copyMem b s q) :
    (Copy.ARM64.readJob u).toJob = copyJob q := by
  change u.readReg64 .x0 = frame s+72 at p
  have h72 := copySlot72 e ok
  have h80 := copySlot80 e ok
  have h88 := copySlot88 e ok
  have h96 := copySlot96 e ok
  have h104 := copySlot104 e ok
  have h112 := copySlot112 e ok
  simp at h72 h80 h88 h96 h104 h112
  simp [Copy.ARM64.readJob,Copy.ARM64.descriptorWord,p,mem,BitVec.add_assoc,h72,h80,h88,h96,h104,h112,
    Copy.WordJob.toJob,copyJob,bytesWord e.valid]

theorem copyInside (v : Valid q) (sel : selected q) {x : Word}
    (h : Copy.Within (ptr s+allocation q).toNat (bytes q) x.toNat) :
    Contains (ptr s) q.extent x := by
  have limit : (allocation q).toNat + bytes q ≤ q.extent := by
    obtain ⟨size,tgt,_,list,n⟩ := v.app sel
    rcases (v.stream sel).target with g|app
    · have := g.1.symm.trans tgt
      contradiction
    · have limit := app.2.2.2
      rw [size,list,n,countWord v] at limit
      simpa only [bytes,Nat.mul_comm] using limit
  obtain ⟨lo,hi⟩ := h
  let j := x.toNat - (ptr s+allocation q).toNat
  have small : j < bytes q := by unfold j; omega
  have eq := congrArg (BitVec.ofNat 64) (Nat.add_sub_of_le lo)
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.ofNat_toNat] at eq
  refine ⟨⟨(allocation q).toNat+j,by omega⟩,?_⟩
  simp only [Fin.val_mk,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc]
  exact eq.symm

end Libp2p.OnOpenStream.ARM64
