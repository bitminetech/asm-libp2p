import Proofs.GSSendExtARM64Fill
namespace Libp2p.GSSendExt.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem send (e : CallBoundary b s q) (res : Reserved b s q) (nz : place q ≠ 0)
    (h : Ready s t (b+56) (allocated b s q) q) :
    ∃ u, Segment b t (fillPhase b s (atPayload s q)) u ∧ Args s u (b-44320) (b+108) (offered b s q) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,mem⟩,ar,off⟩ := h
  have st0 := res.full
  have im0 := fullImage e st0
  have state := (pointers e res).1
  have peer := peerAfter e res nz
  have rd := (e.request 40 (by decide) (by decide)).1
  have wr := (e.request 8 (by decide) (by decide)).2
  have w0 := (st0.2.2.1 _ _).trans (e.payloadWrite nz 0 (by decide))
  have st1 := byteStable st0 (a:=(atPayload s q)+word 0)
    (.inl (.inr (.inl (payloadOwned e.valid nz (by decide))))) 50
  have im1 := fullImage e st1
  have w1 := (st1.2.2.1 _ _).trans (e.payloadWrite nz 1 (by decide))
  have st2 := byteStable st1 (a:=(atPayload s q)+word 1)
    (.inl (.inr (.inl (payloadOwned e.valid nz (by decide))))) 2
  have im2 := fullImage e st2
  have w2 := (st2.2.2.1 _ _).trans (e.payloadWrite nz 2 (by decide))
  have st3 := byteStable st2 (a:=(atPayload s q)+word 2)
    (.inl (.inr (.inl (payloadOwned e.valid nz (by decide))))) 80
  have im3 := fullImage e st3
  have w3 := (st3.2.2.1 _ _).trans (e.payloadWrite nz 3 (by decide))
  have st4 := byteStable st3 (a:=(atPayload s q)+word 3)
    (.inl (.inr (.inl (payloadOwned e.valid nz (by decide))))) 1
  have im4 := fullImage e st4
  have g0 := st0.2.1 _ _ (e.stack 16 (by decide)).1
  have g1 := st4.2.1 _ _ rd
  have g2 := (st4.2.2.1 _ _).trans wr
  have imFilled := fullImage e (thenWrite st0 (widen (fillStable e.valid nz b s) (workInside s q)))
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,atPayload,GSSendExt.address,bytes,wire,GSRpc.emit,offered,filled,fill,Kept] at ip live stk env fp mem ar off state peer g0 g1 g2 w0 w1 w2 w3 im0 im1 im2 im3 im4 sp imFilled
  have same := env
  simp [ambient,stk,live] at same
  let path : List (Fin 30) := [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
  have all : Located b t path ∧ trace b t path = fillPhase b s (atPayload s q) ∧
      (roll b t path).pc = b-44320 ∧ (roll b t path).status = .Running ∧ (roll b t path).sp = frame s ∧ ambient (roll b t path) = ambient {s with sp := frame s} ∧ Kept s (roll b t path) ∧ (roll b t path).readReg64 .x29 = frame s ∧ (roll b t path).mem = offered b s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .lr = b+108 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,Kept,ambient,same,ar,off,state,peer,g0,g1,g2,w0,w1,w2,w3,im0,im1,im2,im3,im4,sp,imFilled,atPayload,GSSendExt.address,bytes,wire,GSRpc.emit,offered,filled,fill,Kept,fillPhase]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  obtain ⟨l,tr,pc,lv,st,am,rg,ft,me,pt,ar,lr⟩ := all
  exact ⟨_,tr ▸ l.run,pc,lv,st,am,rg,ft,me,pt,ar,lr⟩

end Libp2p.GSSendExt.ARM64
