import Proofs.FanoutMaintainX86_64Capacity
import Proofs.FanoutMaintainChange

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem choose (e : Boundary rights c s) (h : Capacity c s t)
    (need : (retained c.a.q).length < goal c.a.q) :
    ∃ u, Segment rights c.base t (chooseEvents c) u ∧ ScanAt c s u (c.base+275) ∧
      Choosing c.a (view u.mem) := by
  have pc := h.ipAt
  rw [if_pos need] at pc
  have loc : c.localWord (c.frame+56) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have w2 : c.a.edit c.a.transfer := .inr (.inr (.inl rfl))
  have w3 : c.a.edit (c.a.transfer+16) := .inr (.inr (.inr (.inl rfl)))
  have w4 : c.a.edit (c.a.transfer+24) := .inr (.inr (.inr (.inr (.inl rfl))))
  have minus := deficitWord c.a.q need
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have apeers := h.peers
  have acolumn := h.column
  have atransfer := h.transfer
  have alist := h.list
  have astop := h.stop
  have aamount := h.amount
  have loaded0 := loaded e h.frame
  have tmp : c.localWord (c.frame-8) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))
  let m1 := poke t.mem (c.frame+56) (word (deficit c.a.q))
  have f1 : Same c s m1 := Same.writeAt e h.frame (.inl loc) _
  have s1 : Slots c s (view m1) := by
    unfold m1
    rw [writeView]
    exact h.saved.adjust e (deficit c.a.q)
  have wr1 := (e.writes (c.frame+56) (.inl loc))
  have code1 := loaded e f1
  let m2 := poke m1 (c.a.transfer) (word c.a.q.count)
  have f2 : Same c s m2 := Same.writeAt e f1 (.inr w2) _
  have s2 : Slots c s (view m2) := by
    unfold m2
    rw [writeView]
    exact s1.edit e w2 _
  have wr2 := (e.writes (c.a.transfer) (.inr w2))
  have code2 := loaded e f2
  let m3 := poke m2 (c.a.transfer+16) (0)
  have f3 : Same c s m3 := Same.writeAt e f2 (.inr w3) _
  have s3 : Slots c s (view m3) := by
    unfold m3
    rw [writeView]
    exact s2.edit e w3 _
  have wr3 := (e.writes (c.a.transfer+16) (.inr w3))
  have code3 := loaded e f3
  let m4 := poke m3 (c.a.transfer+24) (4)
  have f4 : Same c s m4 := Same.writeAt e f3 (.inr w4) _
  have s4 : Slots c s (view m4) := by
    unfold m4
    rw [writeView]
    exact s3.edit e w4 _
  have wr4 := (e.writes (c.a.transfer+24) (.inr w4))
  have code4 := loaded e f4
  let m5 := poke m4 (c.frame-8) (c.base+275)
  have f5 : Same c s m5 := Same.writeAt e f4 (.inl tmp) _
  have s5 : Slots c s (view m5) := by
    unfold m5
    rw [writeView]
    exact s4.temp e tmp (tempret c) _
  have wr5 := (e.writes (c.frame-8) (.inl tmp))
  have count : peek m1 (c.frame+48) = word c.a.q.count := by
    rw [readView]
    exact s1.count
  have rd48 := (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have d1 : Before c.a (view m1) :=
    (localUntouched e t.mem loc _).before e.geometry h.data
  have d4 : Choosing c.a (view m4) := by
    simp only [m4,m3,m2,writeView]
    exact Before.choose e.geometry d1
  have d5 : Choosing c.a (view m5) :=
    (localUntouched e m4 tmp _).choosing e.geometry d4
  have link : peek m5 (c.frame-8) = c.base+275 := localRead _ _ _
  have target := e.candidatesPC
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,m1,m2,m3,m4,m5] at aipAt astack alive apeers acolumn atransfer alist astop aamount loaded0 wr1 code1 wr2 code2 wr3 code3 wr4 code4 wr5 count rd48 link target minus
  let path : List (Fin 100) := [57, 58, 59, 60, 61, 62, 63]
  have run : Located c.base t path ∧ trace t path = chooseEvents c ∧ (∀ o ∈ chooseEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      chooseEvents,m1,m2,m3,m4,m5,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,aamount,loaded0,wr1,code1,wr2,code2,wr3,code3,wr4,code4,wr5,count,rd48,link,target,minus]
  let u := roll t path
  have mem : u.mem = m5 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      chooseEvents,m1,m2,m3,m4,m5,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,aamount,loaded0,wr1,code1,wr2,code2,wr3,code3,wr4,code4,wr5,count,rd48,link,target,minus]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨h.live,by rw [mem];exact f5,?_,
    by rw [mem];exact s5⟩,?_,?_,?_,?_,?_,?_,?_⟩,
    by rw [mem];exact d5⟩
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      chooseEvents,m1,m2,m3,m4,m5,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,aamount,loaded0,wr1,code1,wr2,code2,wr3,code3,wr4,code4,wr5,count,rd48,link,target,minus] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      chooseEvents,m1,m2,m3,m4,m5,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,aamount,loaded0,wr1,code1,wr2,code2,wr3,code3,wr4,code4,wr5,count,rd48,link,target,minus]

theorem collect (e : Boundary rights c s) (h : Capacity c s t)
    (need : (retained c.a.q).length < goal c.a.q) :
    ∃ u v, Segment rights c.base t (chooseEvents c) u ∧ ScanRun rights c (c.base+275) (initial c.a.q) u v ∧
      At c s v (c.base+275) ∧ Collected c.a (view v.mem) := by
  obtain ⟨u,step,atU,data⟩ := choose e h need
  obtain ⟨v,run,atV,_,away,count,contents⟩ :=
    invokeScan e atU (.inl rfl) (.inl rfl) data.inputs data.transfer
  exact ⟨u,v,step,run,atV,data.scanned e.geometry away count contents⟩

end Libp2p.FanoutMaintain.X86_64
