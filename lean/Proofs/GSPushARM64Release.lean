import Proofs.GSPushARM64Gates

namespace Libp2p.GSPush.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem release (e : CallBoundary b s q) (h : Probe s t (b+156)) :
    ∃ u, Segment b t (releasePhase b s) u ∧ Args b s u q := by
  let path : List (Fin 43) := [39,40]
  obtain ⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩ := h
  have im := loaded e (widen (spilled s) (fun _ h => .inl h))
  have im1 := loaded e (widen (savedOk s) within)
  have gw := ((spilled s).2.2.1 _ _).trans e.peerWrite
  simp [ambient,saved,BitVec.sub_eq_add_neg,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream] at im im1 gw live stack other ip mem pt ar
  have all : Located b t path ∧ trace b t path = releasePhase b s ∧
      ((roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧
      Kept s (roll b t path)) ∧
      (roll b t path).pc = b-51552 ∧ (roll b t path).mem = saved s ∧
      ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧
      (roll b t path).readReg64 .lr = b+164 := by
    simp [path,releasePhase,saved,Kept,BitVec.sub_eq_add_neg,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
      evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,isOne,isLast,over,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream,
      im,im1,gw,live,stack,other,ip,mem,pt,ar]
    intro i hi h29 h30 h31
    have prior := regs i hi h29 h30 h31
    simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31] at prior ⊢
    exact prior
  obtain ⟨l,tr,⟨live,stack,other,regs⟩,ip,mem,pt,ar,lr⟩ := all
  exact ⟨_,tr ▸ l.run,⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar,lr⟩⟩

end Libp2p.GSPush.ARM64
