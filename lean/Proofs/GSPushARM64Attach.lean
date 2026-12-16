import Proofs.GSPushARM64Chunk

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


theorem attach (e : CallBoundary b s q) (ok : accept q)
    (h : Probe s t (b+128)) (filled : Filled s t q) :
    ∃ u, Segment b t (attachPhase b s q) u ∧ Done b s u q := by
  let path : List (Fin 43) := [32,33,34,35,36,37,38]
  obtain ⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩ := h
  obtain ⟨st,qu,ch,ln⟩ := filled
  have lk := linkCell e.valid ok (ptr s)
  have tl := streamCell e.valid ok.1 (ptr s) 96 (by decide) (by decide)
  have bys := streamCell e.valid ok.1 (ptr s) 104 (by decide) (by decide)
  have spill := widen (spilled s) (Q:=owned s q) (fun _ h => .inl h)
  have l := spill.word (p:=link (ptr s) q) (v:=q.heap.offset)
    (fun _ h => .inr (.inl (cellBytes lk h)))
  have j := l.word (p:=stream (ptr s) q+96) (v:=q.heap.offset)
    (fun _ h => .inr (.inl (cellBytes tl h)))
  have c := j.word (p:=stream (ptr s) q+104) (v:=q.queued+q.length)
    (fun _ h => .inr (.inl (cellBytes bys h)))
  have r := c.word (p:=arg s+8) (v:=1) (fun _ h => .inr (.inr h))
  have g0 := (spill.2.2.1 _ _).trans (grantCell e lk).2
  have g1 := (l.2.2.1 _ _).trans (grantCell e tl).2
  have g2 := (j.2.2.1 _ _).trans (grantCell e bys).2
  have g3 := (c.2.2.1 _ _).trans e.peerWrite
  have im0 := loaded e spill
  have im1 := loaded e l
  have im2 := loaded e j
  have im3 := loaded e c
  have im4 := loaded e r
  simp [ambient,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream] at im0 im1 im2 im3 im4 g0 g1 g2 g3 live stack other ip mem pt ar st qu ch ln
  have all : Located b t path ∧ trace b t path = attachPhase b s q ∧
      ((roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧
      Kept s (roll b t path)) ∧
      (roll b t path).pc = b+164 ∧ (roll b t path).mem = result s q ∧
      ptr (roll b t path) = 0 := by
    simp [path,attachPhase,result,reference,ok,enqueue,Kept,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
      evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,isOne,isLast,over,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream,
      im0,im1,im2,im3,im4,g0,g1,g2,g3,live,stack,other,ip,mem,pt,ar,st,qu,ch,ln]
    intro i hi h29 h30 h31
    have prior := regs i hi h29 h30 h31
    simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),
      keepSmall hi 2#5 (by decide)] at prior ⊢
    exact prior
  obtain ⟨l,tr,⟨live,stack,other,regs⟩,ip,mem,status⟩ := all
  exact ⟨_,tr ▸ l.run,⟨⟨live,stack,other,regs⟩,ip,mem,status⟩⟩

end Libp2p.GSPush.ARM64
