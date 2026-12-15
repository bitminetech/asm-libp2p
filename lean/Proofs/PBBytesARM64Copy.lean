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


theorem runcopyStep (e : CallBoundary b s q) {a d v : Word} {x : Byte}
    (atpc : Held s t q (b+112) a d v) (st : Stable (owned s q) s.mem t.mem)
    (dw : Writable s q d) (nz : v ≠ 0)
    (ar : Readable s q a) (byte : s.mem.read8 a = x) :
    ∃ u, Segment b t (copyStep b a d) u ∧ Held s u q (b+112) (a+1) (d+1) (v - 1) ∧
      u.mem = Memory.write8 t.mem d x ∧ Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 39) := [28, 29, 30, 31, 32, 33, 34]
  have im := loaded e st
  obtain ⟨pc,live,⟨env,regs⟩,req,src,dst,output,cur,val⟩ := atpc
  have wh := byteStable st dw.1 x
  have im2 := loaded e wh
  have gw := (st.2.2.1 _ _).trans dw.2
  have payload := (st.read8 a ar.1).trans byte
  have gr := st.2.1 _ _ ar.2
  change v ≠ 0#64 at nz
  simp [ptr,arg,input,out,dest,address,word,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,ambient] at pc env req src dst output cur val
  have all : Located b t path ∧ trace b t path = copyStep b a d ∧
      Held s (roll b t path) q (b+112) (a+1) (d+1) (v - 1) ∧
      (roll b t path).mem = Memory.write8 t.mem d x := by
    simp [path,copyStep,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,testSmall,im,pc,live,req,src,dst,output,cur,val,env,im2,gw,payload,gr,nz] <;> (intro j hj; have g := regs j hj; simp [State.readReg64,RegFile.read,RegFile.write,keepReg j hj 0#5 (by decide),keepReg j hj 1#5 (by decide),keepReg j hj 2#5 (by decide),keepReg j hj 3#5 (by decide),keepReg j hj 4#5 (by decide),keepReg j hj 5#5 (by decide),keepReg j hj 6#5 (by decide)] at g ⊢; exact g)
  obtain ⟨loc,tr,held,mem⟩ := all
  exact ⟨_,tr ▸ loc.run,held,mem,by rw [mem]; exact wh⟩

end Libp2p.PBBytes.ARM64
