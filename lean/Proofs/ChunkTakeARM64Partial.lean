import Proofs.OnStreamCloseARM64Ready
import Proofs.ChunkTakeARM64Book

namespace Libp2p.ChunkTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem keepHead (e : CallBoundary b s q) (pending : ¬complete q) (h : Booked b s t q) :
    ∃ u, Segment b t (partialHead b) u ∧ Done b s u q := by
  obtain ⟨live,sp,env,regs,pt,ar,mem,ip,streamReg,ck⟩ := h
  rw [if_neg pending] at ip
  have im := loaded e (widen (updatedOk s q) (within e))
  have same : result s q = updated s q := by
    unfold result reference
    rw [if_neg pending]
    rfl
  simp [ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
      word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg] at ip sp
  let path : List (Fin 43) := [33, 34]
  have all : Located b t path ∧ trace b t path = partialHead b ∧
      (roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧ Kept s (roll b t path) ∧
      (roll b t path).pc = b+164 ∧ (roll b t path).mem = updated s q ∧ ptr (roll b t path) = 0 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
      evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,OnStreamClose.ARM64.carry,
      HeapFree.ARM64.equalFlag,HeapFree.ARM64.nilFlag,Kept,ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
      word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg,
      partialHead,im,live,sp,env,pt,ar,mem,ip,streamReg,ck]
    refine ⟨?_,?_⟩
    · simpa [ambient,sp,live,e.running,frame,BitVec.sub_eq_add_neg] using env
    all_goals
      intro i hi h29 h30 h31
      have orig := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at orig
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,orig,keepSmall hi 0#5 (by decide)]
  obtain ⟨l,tr,v,w,o,k,ip,mem,z⟩ := all
  exact ⟨_,tr ▸ l.run,⟨⟨v,w,o,k⟩,ip,mem.trans same.symm,z⟩⟩

end Libp2p.ChunkTake.ARM64
