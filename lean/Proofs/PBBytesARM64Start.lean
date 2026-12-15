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


theorem runstartTrace (e : CallBoundary b s q) :
    ∃ u, Segment b s (startTrace b s) u ∧ Held s u q (b+32) (source (arg s) q) (dest (input s) q) q.key ∧
      u.mem = s.mem ∧ Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 39) := [0, 1, 2, 3, 4, 5, 6, 7]
  obtain ⟨field,_,src,dst⟩ := e.fields
  have hf := e.field
  have hd := e.dst
  have hs := e.src
  simp [ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read] at field src dst hf hd hs
  have all : Located b s path ∧ trace b s path = startTrace b s ∧
      Held s (roll b s path) q (b+32) (source (arg s) q) (dest (input s) q) q.key ∧
      (roll b s path).mem = s.mem := by
    simp [path,startTrace,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,
      allowed,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,testSmall,field,src,dst,hf,hd,hs] <;> (intro j hj; simp [State.readReg64,RegFile.read,RegFile.write,keepReg j hj 0#5 (by decide),keepReg j hj 1#5 (by decide),keepReg j hj 2#5 (by decide),keepReg j hj 3#5 (by decide),keepReg j hj 4#5 (by decide),keepReg j hj 5#5 (by decide),keepReg j hj 6#5 (by decide)])
  obtain ⟨loc,tr,held,mem⟩ := all
  exact ⟨_,tr ▸ loc.run,held,mem,by rw [mem]; exact initial s q⟩

end Libp2p.PBBytes.ARM64
