import Proofs.FanoutListX86_64Stop

namespace Libp2p.FanoutList.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem publish (e : Boundary rights c s) (h : ReportAt c s t) :
    ∃ u, Segment rights c.base t (publishEvents c) u ∧ ScanAt c s u (c.base+254) ∧
      Ready c.a (view u.mem) ∧ Candidates.Transfer (view u.mem).read64 c.a.transfer (finalScan c.a.q) := by
  have args := h.data.restored e.geometry
  have slots := h.saved.restored e
  have w1 : c.writable (c.a.transfer) := .inr (.inr (.inr (.inl rfl)))
  have w2 : c.writable (c.a.transfer+16) := .inr (.inr (.inr (.inr (.inl rfl))))
  have w3 : c.writable (c.a.transfer+32) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  have f0 := h.frame
  have code0 := loaded e f0
  let n1 := poke t.mem (c.a.transfer) (word c.a.q.count)
  have f1 : Same c s n1 := Same.writeAt e f0 w1 _
  have code1 := loaded e f1
  have wr1 := (e.writes (c.a.transfer) w1)
  let n2 := poke n1 (c.a.transfer+16) (4)
  have f2 : Same c s n2 := Same.writeAt e f1 w2 _
  have code2 := loaded e f2
  have wr2 := (e.writes (c.a.transfer+16) w2)
  let n3 := poke n2 (c.a.transfer+32) (0xfff0000000000000)
  have f3 : Same c s n3 := Same.writeAt e f2 w3 _
  have code3 := loaded e f3
  have wr3 := (e.writes (c.a.transfer+32) w3)
  have rd := (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have count : peek t.mem (c.frame+48) = word c.a.q.count := by
    rw [readView]
    exact h.saved.count
  have updated : view n3 = restore c.a (view t.mem) := by
    simp only [n3,n2,n1,writeView,restore] <;> rfl
  have key : Slots c s (view n3) := by rw [updated]; exact slots
  have pre : Ready c.a (view n3) ∧ Candidates.Transfer (view n3).read64 c.a.transfer (finalScan c.a.q) :=
    by rw [updated]; exact args
  have w4 : c.localWord (c.frame-8) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))
  let n4 := poke n3 (c.frame-8) (c.base+254)
  have f4 : Same c s n4 := Same.writeAt e f3 (.inl w4) _
  have keep : Slots c s (view n4) := by
    unfold n4
    rw [writeView]
    exact key.temp e w4 (tempret c) _
  have data := (localUntouched e n3 w4 (c.base+254)).ready e.geometry pre.1 pre.2
  have wr4 := e.writes _ (.inl w4)
  have target := e.candidatesPC
  have alive := h.live
  have aipAt := h.ipAt
  have apeers := h.peers
  have acolumn := h.column
  have atransfer := h.transfer
  have alist := h.list
  have astack := h.stack
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,publishEvents,n1,n2,n3,n4] at code0 code1 wr1 code2 wr2 code3 wr3 count rd wr4 target alive aipAt apeers acolumn atransfer alist astack
  let path : List (Fin 57) := [49, 50, 51, 52, 53, 54]
  have run : Located c.base t path ∧ trace t path = publishEvents c ∧ (∀ o ∈ publishEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      publishEvents,n1,n2,n3,n4,
      code0,code1,wr1,code2,wr2,code3,wr3,count,rd,wr4,target,alive,aipAt,apeers,acolumn,atransfer,alist,astack]
  let u := roll t path
  have mem : u.mem = n4 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      publishEvents,n1,n2,n3,n4,
      code0,code1,wr1,code2,wr2,code3,wr3,count,rd,wr4,target,alive,aipAt,apeers,acolumn,atransfer,alist,astack]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [mem];exact f4,?_,by rw [mem];exact keep⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩,by rw [mem]; exact data⟩
  · exact h.live
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      publishEvents,n1,n2,n3,n4,
      code0,code1,wr1,code2,wr2,code3,wr3,count,rd,wr4,target,alive,aipAt,apeers,acolumn,atransfer,alist,astack] using h.keep
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      publishEvents,n1,n2,n3,n4,
      code0,code1,wr1,code2,wr2,code3,wr3,count,rd,wr4,target,alive,aipAt,apeers,acolumn,atransfer,alist,astack]
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      publishEvents,n1,n2,n3,n4,
      code0,code1,wr1,code2,wr2,code3,wr3,count,rd,wr4,target,alive,aipAt,apeers,acolumn,atransfer,alist,astack]
  · unfold ret
    rw [mem,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      publishEvents,n1,n2,n3,n4,
      code0,code1,wr1,code2,wr2,code3,wr3,count,rd,wr4,target,alive,aipAt,apeers,acolumn,atransfer,alist,astack]]
    exact localRead _ _ _
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      publishEvents,n1,n2,n3,n4,
      code0,code1,wr1,code2,wr2,code3,wr3,count,rd,wr4,target,alive,aipAt,apeers,acolumn,atransfer,alist,astack]

theorem report (e : Boundary rights c s) (h : ReportAt c s t) :
    ∃ u v, Segment rights c.base t (publishEvents c) u ∧ ScanRun rights c (c.base+254) (finalScan c.a.q) u v ∧
      At c s v (c.base+254) ∧ v.regs.rax = 0 ∧ Output c.a (view v.mem).read64 (view v.mem).read32 := by
  obtain ⟨u,ran,entry,pre,hdr⟩ := publish e h
  obtain ⟨v,scan,atV,zero,away,count,items⟩ :=
    invokeScan e entry (.inr rfl) (.inr rfl) pre.inputs hdr
  exact ⟨u,v,ran,scan,atV,zero,pre.output e.geometry hdr away count items⟩

end Libp2p.FanoutList.X86_64
