import Proofs.GSPushARM64Probe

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


theorem runTag (e : CallBoundary b s q)  :
    ∃ u, Segment b s (tagPhase b s q) u ∧
      Probe s u (if q.tag >>> 32 = 1 then b+32 else b+156) ∧ u.readReg64 .x2 = record (ptr s) q := by
  let path : List (Fin 43) := [0, 1, 2, 3, 4, 5, 6, 7]

  have cmpOne (x : Word) : (AddWithCarry64 x 18446744073709551614#64 true).2.z = decide (x = 1#64) := isOne x
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have im := loaded e (widen (spilled s) (fun _ h => .inl h))
  have gc := peerCell e.valid (ptr s) 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at gc
  have gr := (spilled s).2.1 _ _ (grantCell e gc).1
  have gi := (spilled s).2.1 _ _ e.peerRead
  have pe := (spillFields e).peer
  have tag := (spillFields e).tag
  simp [ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,BitVec.sub_eq_add_neg,spills,record,chunk,stream] at im g0 g1 al sp gr gi pe tag
  have all : Located b s path ∧ trace b s path = tagPhase b s q ∧
      ((roll b s path).status = .Running ∧ (roll b s path).sp = frame s ∧ ambient (roll b s path) = ambient {s with sp := frame s} ∧
      Kept s (roll b s path)) ∧ (roll b s path).pc = (if q.tag >>> 32 = 1 then b+32 else b+156) ∧ (roll b s path).mem = spills s ∧ ptr (roll b s path) = ptr s ∧ arg (roll b s path) = arg s ∧ (roll b s path).readReg64 .x2 = record (ptr s) q := by
    by_cases h : q.tag >>> 32 = 1#64
    all_goals simp [path,tagPhase,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
      evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,cmpOne,isLast,over,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,
      word,HeapFree.word,frame,BitVec.sub_eq_add_neg,spills,record,chunk,stream,g0,g1,al,sp,gr,gi,pe,tag,im,Kept,h]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),
      keepSmall hi 3#5 (by decide)]
  obtain ⟨l,tr,⟨live,stack,other,regs⟩,ip,mem,pt,ar,data⟩ := all
  exact ⟨_,tr ▸ l.run,⟨⟨live,stack,other,regs⟩,ip,mem,pt,ar⟩,data⟩

end Libp2p.GSPush.ARM64
