import Proofs.GSPushARM64Tag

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


theorem runFlags (e : CallBoundary b s q) (h : Probe s t (b+32))
    (peer : t.readReg64 .x2 = record (ptr s) q) :
    ∃ u, Segment b t (flagsPhase b s q) u ∧
      Probe s u (if q.flags &&& 2#64 = 0#64 then b+156 else b+44) ∧ u.readReg64 .x2 = record (ptr s) q := by
  let path : List (Fin 43) := [8, 9, 10]
  obtain ⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩ := h
  have im := loaded e (widen (spilled s) (fun _ h => .inl h))
  have gc := peerCell e.valid (ptr s) 72 (by decide) (by decide)
  have gr := (spilled s).2.1 _ _ (grantCell e gc).1
  have data := (spillFields e).flags
  have last (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = 18446744073709551615#64) := isLast x
  simp [ambient,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream] at im gr data live stack other ip mem pt ar peer
  have all : Located b t path ∧ trace b t path = flagsPhase b s q ∧
      ((roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧
      Kept s (roll b t path)) ∧ (roll b t path).pc = (if q.flags &&& 2#64 = 0#64 then b+156 else b+44) ∧ (roll b t path).mem = spills s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x2 = record (ptr s) q := by
    by_cases test : q.flags &&& 2#64 = 0#64
    all_goals simp [path,flagsPhase,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
      evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,isOne,isLast,over,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream,im,gr,data,live,stack,other,ip,mem,pt,ar,peer,last,test,Kept]
    all_goals
      intro i hi h29 h30 h31
      have prior := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 3#5 (by decide)] at prior ⊢
      exact prior
  obtain ⟨l,tr,⟨live,stack,other,regs⟩,ip,mem,pt,ar,data⟩ := all
  exact ⟨_,tr ▸ l.run,⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩,data⟩

theorem runPeer (e : CallBoundary b s q) (h : Probe s t (b+44))
    (peer : t.readReg64 .x2 = record (ptr s) q) :
    ∃ u, Segment b t (peerPhase b s q) u ∧
      Probe s u (if q.outbound = 18446744073709551615#64 then b+156 else b+56) ∧ u.readReg64 .x3 = q.outbound := by
  let path : List (Fin 43) := [11, 12, 13]
  obtain ⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩ := h
  have im := loaded e (widen (spilled s) (fun _ h => .inl h))
  have gc := peerCell e.valid (ptr s) 80 (by decide) (by decide)
  have gr := (spilled s).2.1 _ _ (grantCell e gc).1
  have data := (spillFields e).outbound
  have last (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = 18446744073709551615#64) := isLast x
  simp [ambient,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream] at im gr data live stack other ip mem pt ar peer
  have all : Located b t path ∧ trace b t path = peerPhase b s q ∧
      ((roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧
      Kept s (roll b t path)) ∧ (roll b t path).pc = (if q.outbound = 18446744073709551615#64 then b+156 else b+56) ∧ (roll b t path).mem = spills s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x3 = q.outbound := by
    by_cases test : q.outbound = 18446744073709551615#64
    all_goals simp [path,peerPhase,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
      evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,isOne,isLast,over,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream,im,gr,data,live,stack,other,ip,mem,pt,ar,peer,last,test,Kept]
    all_goals
      intro i hi h29 h30 h31
      have prior := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 3#5 (by decide)] at prior ⊢
      exact prior
  obtain ⟨l,tr,⟨live,stack,other,regs⟩,ip,mem,pt,ar,data⟩ := all
  exact ⟨_,tr ▸ l.run,⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩,data⟩

end Libp2p.GSPush.ARM64
