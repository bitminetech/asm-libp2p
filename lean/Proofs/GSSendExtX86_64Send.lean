import Proofs.GSSendExtX86_64Fill
namespace Libp2p.GSSendExt.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem send (e : Boundary r b s q) (res : Reserved b s q) (nz : place q ≠ 0)
    (h : Ready s t (b+62) (allocated b s q) q) :
    ∃ u, Segment r b t (fillPhase b s (atPayload s q)) u ∧ Args s u (b-48080) (b+97) (offered b s q) := by
  obtain ⟨⟨ip,live,regs,stk,mem⟩,ar,off⟩ := h
  have st0 := res.full
  have im0 := fullImage e st0
  have state := (pointers e res).1
  have peer := peerAfter e res nz
  have rd := (e.request 40 (by decide) (by decide)).1
  have wr := (e.request 8 (by decide) (by decide)).2
  have w0 := (e.payloadWrite nz 0 (by decide))
  have st1 := byteStable st0 (a:=(atPayload s q)+word 0)
    (.inl (.inr (.inl (payloadOwned e.valid nz (by decide))))) 50
  have im1 := fullImage e st1
  have w1 := (e.payloadWrite nz 1 (by decide))
  have st2 := byteStable st1 (a:=(atPayload s q)+word 1)
    (.inl (.inr (.inl (payloadOwned e.valid nz (by decide))))) 2
  have im2 := fullImage e st2
  have w2 := (e.payloadWrite nz 2 (by decide))
  have st3 := byteStable st2 (a:=(atPayload s q)+word 2)
    (.inl (.inr (.inl (payloadOwned e.valid nz (by decide))))) 80
  have im3 := fullImage e st3
  have w3 := (e.payloadWrite nz 3 (by decide))
  have st4 := byteStable st3 (a:=(atPayload s q)+word 3)
    (.inl (.inr (.inl (payloadOwned e.valid nz (by decide))))) 1
  have im4 := fullImage e st4
  have g0 := (e.stack _ (.inr (.inl rfl))).1
  have g1 := rd
  have g2 := wr
  have push := (e.stack _ (.inl rfl)).2
  have leaf := e.publishPC
  have imFilled := fullImage e (thenWrite st0 (widen (fillStable e.valid nz b s) (workInside s q)))
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,atPayload,GSSendExt.address,bytes,wire,GSRpc.emit,offered,filled,fill,Kept] at ip live stk mem regs ar off state peer g0 g1 g2 w0 w1 w2 w3 im0 im1 im2 im3 im4 push leaf imFilled
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 27) := [15, 16, 17, 18, 19, 20, 21, 22, 23]
  have all : Located b t path ∧ trace t path = fillPhase b s (atPayload s q) ∧
      (∀ o ∈ fillPhase b s (atPayload s q), permits r o) ∧
      (roll t path).rip = b-48080 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = offered b s q ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = s.regs.rsi := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,ar,off,state,peer,g0,g1,g2,w0,w1,w2,w3,im0,im1,im2,im3,im4,push,leaf,imFilled,atPayload,GSSendExt.address,bytes,wire,GSRpc.emit,offered,filled,fill,Kept,fillPhase,callEffect,BitVec.add_comm (place q) s.regs.rdi]
  obtain ⟨l,tr,ok,pc,lv,rg,st,me,pt,ar⟩ := all
  refine ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),pc,lv,rg,st,me,pt,ar,?_⟩
  unfold ret
  rw [st,me,offered,write]
  exact readStored _ _ _

end Libp2p.GSSendExt.X86_64
