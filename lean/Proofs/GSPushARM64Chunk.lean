import Proofs.GSPushARM64Release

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


def Filled (s t : State) (q : Request) :=
  t.readReg64 .x4 = stream (ptr s) q ∧ t.readReg64 .x5 = q.queued+q.length ∧
  t.readReg64 .x6 = q.heap.offset ∧ t.readReg64 .x8 = link (ptr s) q

theorem prepare (e : CallBoundary b s q) (ok : accept q)
    (h : Probe s t (b+88)) (chosen : Selected s t q) :
    ∃ u, Segment b t (chunkPhase b s q ++ if q.tail = -1 then emptyPhase b else fullPhase b) u ∧
      Probe s u (b+128) ∧ Filled s u q := by
  obtain ⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩ := h
  obtain ⟨st,qu⟩ := chosen
  have im := loaded e (widen (spilled s) (fun _ h => .inl h))
  have rd := (spilled s).2.1
  have gi := rd _ _ e.request
  have gl := rd _ _ (grantCell e (chunkCell e.valid (ptr s))).1
  have gt := rd _ _ (grantCell e (streamCell e.valid ok.1 (ptr s) 96 (by decide) (by decide))).1
  have ch := (spillFields e).heap.1
  have len := (spillFields e).length ok
  have tl := (spillFields e).tail ok
  have last (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = 18446744073709551615#64) := isLast x
  simp [ambient,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,spills,record,chunk,stream] at im gi gl gt ch len tl live stack other ip mem pt ar st qu
  by_cases test : q.tail = -1
  · rw [if_pos test]
    let path : List (Fin 43) := [22, 23, 24, 25, 26, 27, 28, 31]
    have test' : q.tail = 18446744073709551615#64 := test
    have all : Located b t path ∧ trace b t path = (chunkPhase b s q ++ emptyPhase b) ∧
        ((roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧
        Kept s (roll b t path)) ∧ (roll b t path).pc = (b+128) ∧ (roll b t path).mem = spills s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ Filled s (roll b t path) q := by
      simp [path,chunkPhase,emptyPhase,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
        evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,isOne,isLast,over,
        ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
        word,HeapFree.word,frame,spills,record,chunk,stream,im,gi,gl,gt,ch,len,tl,live,stack,other,ip,mem,pt,ar,st,qu,last,Kept,Filled,link,test']
      intro i hi h29 h30 h31
      have prior := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 5#5 (by decide),
        keepSmall hi 6#5 (by decide),
        keepSmall hi 7#5 (by decide),
        keepSmall hi 8#5 (by decide)] at prior ⊢
      exact prior
    obtain ⟨l,tr,⟨live,stack,other,regs⟩,ip,mem,pt,ar,data⟩ := all
    exact ⟨_,tr ▸ l.run,⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩,data⟩
  · rw [if_neg test]
    let path : List (Fin 43) := [22, 23, 24, 25, 26, 27, 28, 29, 30]
    have test' : q.tail ≠ 18446744073709551615#64 := test
    have all : Located b t path ∧ trace b t path = (chunkPhase b s q ++ fullPhase b) ∧
        ((roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧
        Kept s (roll b t path)) ∧ (roll b t path).pc = (b+128) ∧ (roll b t path).mem = spills s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ Filled s (roll b t path) q := by
      simp [path,chunkPhase,fullPhase,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
        evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,isOne,isLast,over,
        ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
        word,HeapFree.word,frame,spills,record,chunk,stream,im,gi,gl,gt,ch,len,tl,live,stack,other,ip,mem,pt,ar,st,qu,last,Kept,Filled,link,test']
      intro i hi h29 h30 h31
      have prior := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 5#5 (by decide),
        keepSmall hi 6#5 (by decide),
        keepSmall hi 7#5 (by decide),
        keepSmall hi 8#5 (by decide)] at prior ⊢
      exact prior
    obtain ⟨l,tr,⟨live,stack,other,regs⟩,ip,mem,pt,ar,data⟩ := all
    exact ⟨_,tr ▸ l.run,⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩,data⟩

end Libp2p.GSPush.ARM64
