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


theorem runmore0 (e : CallBoundary b s q) {a d v : Word}
    (atpc : Held s t q (b+32) a d v) (st : Stable (owned s q) s.mem t.mem)
    (dw : Writable s q d) (br : ¬v.toNat < 128) :
    ∃ u, Segment b t (more0 b d) u ∧ Held s u q (b+32) a (d+1) (v >>> 7) ∧
      u.mem = Memory.write8 t.mem d ((v ||| 128).truncate 8) ∧ Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 39) := [8, 9, 10, 11, 12, 13, 14]
  have im := loaded e st
  obtain ⟨pc,live,⟨env,regs⟩,req,src,dst,output,cur,val⟩ := atpc
  have wh := byteStable st dw.1 ((v ||| 128).truncate 8)
  have im2 := loaded e wh
  have gw := (st.2.2.1 _ _).trans dw.2
  have cf := testSmall v
  simp [br] at cf
  simp [BitVec.truncate] at im2
  simp [ptr,arg,input,out,dest,address,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at pc env req src dst output cur val
  have all : Located b t path ∧ trace b t path = more0 b d ∧
      Held s (roll b t path) q (b+32) a (d+1) (v >>> 7) ∧
      (roll b t path).mem = Memory.write8 t.mem d ((v ||| 128).truncate 8) := by
    simp [path,more0,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,testSmall,im,pc,live,req,src,dst,output,cur,val,env,im2,gw,br,cf] <;> (intro j hj; have g := regs j hj; simp [State.readReg64,RegFile.read,RegFile.write,keepReg j hj 0#5 (by decide),keepReg j hj 1#5 (by decide),keepReg j hj 2#5 (by decide),keepReg j hj 3#5 (by decide),keepReg j hj 4#5 (by decide),keepReg j hj 5#5 (by decide),keepReg j hj 6#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,held,mem⟩ := all
  exact ⟨_,tr ▸ loc.run,held,mem,by rw [mem]; exact wh⟩

theorem runmore1 (e : CallBoundary b s q) {a d v : Word}
    (atpc : Held s t q (b+72) a d v) (st : Stable (owned s q) s.mem t.mem)
    (dw : Writable s q d) (br : ¬v.toNat < 128) :
    ∃ u, Segment b t (more1 b d) u ∧ Held s u q (b+72) a (d+1) (v >>> 7) ∧
      u.mem = Memory.write8 t.mem d ((v ||| 128).truncate 8) ∧ Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 39) := [18, 19, 20, 21, 22, 23, 24]
  have im := loaded e st
  obtain ⟨pc,live,⟨env,regs⟩,req,src,dst,output,cur,val⟩ := atpc
  have wh := byteStable st dw.1 ((v ||| 128).truncate 8)
  have im2 := loaded e wh
  have gw := (st.2.2.1 _ _).trans dw.2
  have cf := testSmall v
  simp [br] at cf
  simp [BitVec.truncate] at im2
  simp [ptr,arg,input,out,dest,address,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at pc env req src dst output cur val
  have all : Located b t path ∧ trace b t path = more1 b d ∧
      Held s (roll b t path) q (b+72) a (d+1) (v >>> 7) ∧
      (roll b t path).mem = Memory.write8 t.mem d ((v ||| 128).truncate 8) := by
    simp [path,more1,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,testSmall,im,pc,live,req,src,dst,output,cur,val,env,im2,gw,br,cf] <;> (intro j hj; have g := regs j hj; simp [State.readReg64,RegFile.read,RegFile.write,keepReg j hj 0#5 (by decide),keepReg j hj 1#5 (by decide),keepReg j hj 2#5 (by decide),keepReg j hj 3#5 (by decide),keepReg j hj 4#5 (by decide),keepReg j hj 5#5 (by decide),keepReg j hj 6#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,held,mem⟩ := all
  exact ⟨_,tr ▸ loc.run,held,mem,by rw [mem]; exact wh⟩

end Libp2p.PBBytes.ARM64
