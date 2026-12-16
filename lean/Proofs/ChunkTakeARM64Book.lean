import Proofs.OnStreamCloseARM64Ready
import Proofs.ChunkTakeARM64Loop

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



def Booked (b : Word) (s t : State) (q : Request) :=
  t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧
    Kept s t ∧ ptr t = ptr s ∧ arg t = arg s ∧
  t.mem = updated s q ∧
  t.pc = (if complete q then b+140 else b+132) ∧ t.readReg64 .x2 = stream (ptr s) q ∧
  t.readReg64 .x4 = chunk (ptr s) q

theorem commit (e : CallBoundary b s q) {x y : Word} (h : Held s t q (b+92) x y 0)
    (mem : t.mem = copied s q) :
    ∃ u, Segment b t (commitHead b s q) u ∧ Booked b s u q := by
  obtain ⟨ip,live,sp,env,regs,pt,ar,ck,ln,sent,amount,src,destPtr,val⟩ := h
  have st := copiedOk s q
  have st0 := widen st workOwned
  have im := loaded e st0
  have c1 := streamCell e.valid (ptr s) 104 (by decide) (by decide)
  have c2 := chunkCell e.valid (ptr s) 16 (by decide) (by decide)
  have st1 := st0.word (p:=(arg s)+8) (v:=count q) (fun _ h => .inr (.inr (.inl h)))
  have st2 := st1.word (p:=chunk (ptr s) q+16) (v:=q.sent+count q)
    (fun _ h => .inr (.inl (cellBytes c2 h)))
  have im1 := loaded e st1
  have im2 := loaded e st2
  have im3 := loaded e (widen (updatedOk s q) (within e))

  have g1 := st.2.1 _ _ e.slotRead
  have g2 := st.2.1 _ _ (grantCell e c1).1
  have g3 := (st.2.2.1 _ _).trans e.reportWrite
  have g4 := (st1.2.2.1 _ _).trans (grantCell e c2).2
  have g5 := (st2.2.2.1 _ _).trans (grantCell e c1).2
  have h1 := (st.read64 (a:=arg s+16) (fun i hi h => (e.otherFields _ (workOwned _ h)).1
    ⟨⟨i,hi⟩,rfl⟩)).trans e.fields.slot
  have h2 := (st.read64 (a:=stream (ptr s) q+104) (fun i hi => workOutside e _
    (cellBytes c1 ⟨⟨i,hi⟩,rfl⟩))).trans e.fields.queued
  simp [updated,advance,ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
      word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg] at im1 im2 im3 g1 g2 g3 g4 g5 h1 h2 ip sp pt ar ck ln sent amount
  let path : List (Fin 43) := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
  have all : Located b t path ∧ trace b t path = commitHead b s q ∧
      Booked b s (roll b t path) q := by
    by_cases eq : q.sent+count q = q.length
    all_goals try rw [eq] at im2 im3 g5
    all_goals simp [eq,path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
      evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,OnStreamClose.ARM64.carry,
      HeapFree.ARM64.equalFlag,HeapFree.ARM64.nilFlag,Kept,ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
      word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg,
      commitHead,Booked,updated,advance,complete,im,mem,ip,live,sp,env,pt,ar,ck,ln,sent,amount,src,destPtr,val,im1,im2,im3,g1,g2,g3,g4,g5,h1,h2]
    all_goals refine ⟨?_,?_⟩
    all_goals try simpa [ambient,sp,live,e.running,frame,BitVec.sub_eq_add_neg] using env
    all_goals
      intro i hi h29 h30 h31
      have orig := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at orig
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,orig,keepSmall hi 2#5 (by decide),
        keepSmall hi 3#5 (by decide),
        keepSmall hi 6#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ChunkTake.ARM64
