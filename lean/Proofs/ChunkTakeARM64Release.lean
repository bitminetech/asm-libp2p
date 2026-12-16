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


theorem release (e : CallBoundary b s q) (allSent : complete q) (h : Booked b s t q) :
    ∃ u, Segment b t (removeHead b s q ++ (if q.next = -1 then clearTail b s q else []) ++ releasePhase b) u ∧ Args b s u q := by
  obtain ⟨live,sp,env,regs,pt,ar,mem,ip,streamReg,ck⟩ := h
  rw [if_pos allSent] at ip
  have st := widen (updatedOk s q) (within e)
  have im := loaded e st
  have n := chunkCell e.valid (ptr s) 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at n
  have c1 := streamCell e.valid (ptr s) 88 (by decide) (by decide)
  have c2 := streamCell e.valid (ptr s) 96 (by decide) (by decide)
  have st1 := st.word (p:=stream (ptr s) q+88) (v:=q.next) (fun _ h => .inr (.inl (cellBytes c1 h)))
  have st2 := st1.word (p:=stream (ptr s) q+96) (v:=q.next) (fun _ h => .inr (.inl (cellBytes c2 h)))
  have im1 := loaded e st1
  have im2 := loaded e st2
  have h0 := nextWord e

  have g0 := st.2.1 _ _ (grantCell e n).1
  have g1 := (st.2.2.1 _ _).trans (grantCell e c1).2
  have g2 := (st1.2.2.1 _ _).trans (grantCell e c2).2
  have nilTest (v : Word) : (AddWithCarry64 v 1#64 false).2.z = decide (v = -1#64) :=
    HeapFree.ARM64.nilFlag v
  simp [ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
      word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg] at im1 im2 g0 g1 g2 h0 ip sp pt ar streamReg ck
  by_cases last : q.next = -1
  · rw [if_pos last]
    simp at last
    rw [last] at im1 im2 h0 g2
    let path : List (Fin 43) := [35, 36, 37, 38, 39, 40]
    have all : Located b t path ∧ trace b t path = removeHead b s q ++ clearTail b s q ++ releasePhase b ∧
        (roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧ Kept s (roll b t path) ∧
        (roll b t path).pc = b-41552 ∧ (roll b t path).mem = saved s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+164 := by
      simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
        evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,OnStreamClose.ARM64.carry,
        HeapFree.ARM64.equalFlag,HeapFree.ARM64.nilFlag,Kept,ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
        word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg,
        saved,detach,removeHead,clearTail,releasePhase,im,last,BitVec.sub_eq_add_neg,im1,im2,g0,g1,g2,h0,ip,sp,pt,ar,streamReg,ck,live,sp,env,pt,ar,mem,ip,streamReg,ck,nilTest]
      refine ⟨?_,?_⟩
      · simpa [ambient,sp,live,e.running,frame,BitVec.sub_eq_add_neg] using env
      all_goals
        intro i hi h29 h30 h31
        have orig := regs i hi h29 h30 h31
        simp [State.readReg64,RegFile.read,h31] at orig
        simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,orig,keepSmall hi 3#5 (by decide)]
    obtain ⟨l,tr,v,w,o,k,ip,mem,pt,ar,lr⟩ := all
    exact ⟨_,tr ▸ l.run,⟨⟨v,w,o,k⟩,ip,mem,pt,ar,lr⟩⟩
  · rw [if_neg last]
    simp at last
    let path : List (Fin 43) := [35, 36, 37, 38, 40]
    have all : Located b t path ∧ trace b t path = removeHead b s q ++ [] ++ releasePhase b ∧
        (roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧ Kept s (roll b t path) ∧
        (roll b t path).pc = b-41552 ∧ (roll b t path).mem = saved s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+164 := by
      simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
        evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,OnStreamClose.ARM64.carry,
        HeapFree.ARM64.equalFlag,HeapFree.ARM64.nilFlag,Kept,ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
        word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg,
        saved,detach,removeHead,clearTail,releasePhase,im,last,BitVec.sub_eq_add_neg,im1,im2,g0,g1,g2,h0,ip,sp,pt,ar,streamReg,ck,live,sp,env,pt,ar,mem,ip,streamReg,ck,nilTest]
      refine ⟨?_,?_⟩
      · simpa [ambient,sp,live,e.running,frame,BitVec.sub_eq_add_neg] using env
      all_goals
        intro i hi h29 h30 h31
        have orig := regs i hi h29 h30 h31
        simp [State.readReg64,RegFile.read,h31] at orig
        simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,orig,keepSmall hi 3#5 (by decide)]
    obtain ⟨l,tr,v,w,o,k,ip,mem,pt,ar,lr⟩ := all
    exact ⟨_,tr ▸ l.run,⟨⟨v,w,o,k⟩,ip,mem,pt,ar,lr⟩⟩

end Libp2p.ChunkTake.ARM64
