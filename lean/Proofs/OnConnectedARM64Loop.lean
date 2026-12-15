import Proofs.OnConnectedARM64Memory
namespace Libp2p.OnConnected.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

def pass (b : Word) (s : State) (q : Request) (i : Nat) : List Observation :=
  [(b+120,[]),(b+124,[]),(b+128,[.read (address (arg s) i) 1]),
      (b+132,[.write (address (dest (record (ptr s) q) q) i) 1]),(b+136,[]),(b+140,[])]

theorem advance (e : CallBoundary b s q) (hf : commit q) {i : Nat} (hi : i < 28)
    (cursor : Cursor b s t q i) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (pass b s q i) u ∧ Cursor b s u q (i+1) ∧
      u.mem = Memory.write8 t.mem (address (dest (record (ptr s) q) q) i) (payload q i) ∧
      Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 40) := [30, 31, 32, 33, 34, 35]
  have im := loaded e st
  have val := copyRead e st i hi
  have dst : owned s q (address (dest (record (ptr s) q) q) i) := ⟨hf,.inr (.inr (.inr (.inr ⟨⟨i,hi⟩,rfl⟩)))⟩
  have wh := byteStable st dst (payload q i)
  have im2 := loaded e wh
  have ne : BitVec.ofNat 64 i ≠ 28#64 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp [Nat.mod_eq_of_lt (by omega : i < 2^64)] at h
    omega
  obtain ⟨pc,live,⟨env,regs⟩,src,idx,count,out⟩ := cursor
  have br := zOf (BitVec.ofNat 64 i) 28#64
  simp [ne] at br
  have gr := st.2.1 _ _ (e.frameR i hi)
  have gw := (st.2.2.1 _ _).trans (e.frameW hf i hi)
  simp [ptr,arg,address,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at pc env src idx count out im2 gr gw val
  have all : Located b t path ∧ trace b t path = pass b s q i ∧
      Cursor b s (roll b t path) q (i+1) ∧
      (roll b t path).mem = Memory.write8 t.mem (address (dest (record (ptr s) q) q) i) (payload q i) := by
    simp [path,pass,Cursor,word,BitVec.ofNat_add,address,Preserved,Kept,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,logic,
      pc,live,src,idx,count,out,ne,im,im2,val,gr,gw,env,br] <;> (intro j hj; have g := regs j hj; simp [State.readReg64,RegFile.read,RegFile.write,keepReg j hj 2#5 (by decide),keepReg j hj 6#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,cur,mem⟩ := all
  exact ⟨_,tr ▸ loc.run,cur,mem,by rw [mem]; exact wh⟩

end Libp2p.OnConnected.ARM64
