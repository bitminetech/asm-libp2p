import Proofs.PBBytesARM64Memory
namespace Libp2p.PBBytes.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 44000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



theorem finish (e : CallBoundary b s q) {a d : Word}
    (ht : Held s t q (b+112) a d 0) (st : Stable (owned s q) s.mem t.mem)
    (dist : d - dest (input s) q = word q.total) :
    ∃ u, Segment b t (finishTrace b s) u ∧ Preserved s u ∧ ptr u = 0 ∧
      u.mem = Memory.write64 t.mem (out s) (word q.total) ∧ Footprint s u q := by
  let path : List (Fin 39) := [28,35,36,37,38]
  have wh : Stable (owned s q) s.mem (Memory.write64 t.mem (out s) (word q.total)) :=
    st.word (fun _ h => .inr h)
  have im2 := loaded e wh
  have im := loaded e st
  obtain ⟨pc,live,⟨env,regs⟩,req,src,dst,output,cur,val⟩ := ht

  have gw := (st.2.2.1 _ _).trans e.lengthW
  have lr := regs 30#5 (by decide)
  simp [ptr,arg,input,out,dest,address,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,
    RegFile.read,ambient] at pc env req src dst output cur val im2 gw dist lr
  have all : Located b t path ∧ trace b t path = finishTrace b s ∧
      Preserved s (roll b t path) ∧ ptr (roll b t path) = 0 ∧
      (roll b t path).mem = Memory.write64 t.mem (out s) (word q.total) := by
    simp [path,finishTrace,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,testSmall,im,pc,live,req,src,dst,output,cur,val,env,im2,gw,dist,lr] <;> (intro j hj; have g := regs j hj; simp [State.readReg64,RegFile.read,RegFile.write,keepReg j hj 0#5 (by decide),keepReg j hj 1#5 (by decide),keepReg j hj 2#5 (by decide),keepReg j hj 3#5 (by decide),keepReg j hj 4#5 (by decide),keepReg j hj 5#5 (by decide),keepReg j hj 6#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,abi,zero,mem⟩ := all
  refine ⟨_,tr ▸ loc.run,abi,zero,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact ⟨wh.1,wh.2.2.2⟩

end Libp2p.PBBytes.ARM64
