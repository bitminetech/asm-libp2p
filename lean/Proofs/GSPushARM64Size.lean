import Proofs.GSPushARM64Peer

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


theorem runSize (e : CallBoundary b s q) (h : Probe s t (b+56))
    (idSlot : t.readReg64 .x3 = q.outbound) (v : ready q) :
    ∃ u, Segment b t (sizePhase b s q) u ∧
      Probe s u (if q.limit < q.queued then b+156 else b+88) ∧ Selected s u q := by
  let path : List (Fin 43) := [14, 15, 16, 17, 18, 19, 20, 21]

  obtain ⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩ := h
  have im := loaded e (widen (spilled s) (fun _ h => .inl h))
  have rd := (spilled s).2.1
  have gt := rd _ _ (grantCell e (headerCell e.valid (ptr s) 1312 (by decide) (by decide))).1
  have gs := rd _ _ (grantCell e (streamCell e.valid v (ptr s) 104 (by decide) (by decide))).1
  have gl := rd _ _ (grantCell e (headerCell e.valid (ptr s) 720 (by decide) (by decide))).1
  have tb := (spillFields e).table v
  have qu := (spillFields e).queued v
  have lim := (spillFields e).limit v
  have addr := offset q
  simp [ambient,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream] at im gt gs gl tb qu lim live stack other ip mem pt ar idSlot addr
  have all : Located b t path ∧ trace b t path = sizePhase b s q ∧
      ((roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧
      Kept s (roll b t path)) ∧ (roll b t path).pc = (if q.limit < q.queued then b+156 else b+88) ∧ (roll b t path).mem = spills s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ Selected s (roll b t path) q := by
    by_cases test : q.limit < q.queued
    all_goals simp [path,sizePhase,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
      evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,isOne,isLast,over,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream,Selected,im,gt,gs,gl,tb,qu,lim,live,stack,other,ip,mem,pt,ar,idSlot,addr,test,Kept]
    all_goals
      intro i hi h29 h30 h31
      have prior := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 4#5 (by decide),
      keepSmall hi 5#5 (by decide),
      keepSmall hi 6#5 (by decide)] at prior ⊢
      exact prior
  obtain ⟨l,tr,⟨live,stack,other,regs⟩,ip,mem,pt,ar,data⟩ := all
  exact ⟨_,tr ▸ l.run,⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩,data⟩

end Libp2p.GSPush.ARM64
