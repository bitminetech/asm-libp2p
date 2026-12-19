import Proofs.FanoutListX86_64Scan
import Proofs.FanoutListX86_64Enter

namespace Libp2p.FanoutList.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem choose (e : Boundary rights c s) (h : Entered c s t) (empty : c.a.q.previous = 0) :
    ∃ u, Segment rights c.base t (chooseEvents c) u ∧ ScanAt c s u (c.base+90) ∧ Choosing c.a (view u.mem) := by
  have pc := h.ipAt
  rw [if_pos empty] at pc
  have w : c.a.edit (c.a.transfer+16) := .inr (.inr (.inr (.inl rfl)))
  let m := poke t.mem (c.a.transfer+16) 0
  have frame : Same c s m := Same.writeAt e h.frame (.inr w) 0
  have slots : Slots c s (view m) := by
    unfold m
    rw [writeView]
    exact h.saved.edit e w _
  have pre : Choosing c.a (view m) := by
    unfold m
    rw [writeView]
    exact h.fresh.choose e.geometry
  have code := loaded e h.frame
  have next := loaded e frame
  have live := h.live
  have stack := h.stack
  have addr := h.transfer
  have writeNeed := (e.writes (c.a.transfer+16) (.inr w))
  have writeLink := e.writes _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))
  have target := e.candidatesPC
  let n := poke m (c.frame-8) (c.base+90)
  have safe : Same c s n := Same.writeAt e frame (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))) _
  have keep : Slots c s (view n) := by
    unfold n
    rw [writeView]
    exact slots.temp e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) (tempret c) _
  have data : Choosing c.a (view n) :=
    (localUntouched (x := c.frame-8) e m (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) _).choosing e.geometry pre
  have link : peek n (c.frame-8) = c.base+90 := localRead _ _ _
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,chooseEvents,m,n] at pc code next live stack addr writeNeed writeLink target link
  let path : List (Fin 57) := [16, 17]
  have run : Located c.base t path ∧ trace t path = chooseEvents c ∧ (∀ o ∈ chooseEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      chooseEvents,m,n,
      pc,code,next,live,stack,addr,writeNeed,writeLink,target,link]
  let u := roll t path
  have mem : u.mem = n := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      chooseEvents,m,n,
      pc,code,next,live,stack,addr,writeNeed,writeLink,target,link]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [mem]; exact safe,?_,by rw [mem]; exact keep⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩,by rw [mem]; exact data⟩
  · exact h.live
  · exact h.keep
  all_goals simp [h.peers,h.column,h.transfer,h.list,u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      chooseEvents,m,n,
      pc,code,next,live,stack,addr,writeNeed,writeLink,target,link]

theorem collect (e : Boundary rights c s) (h : Entered c s t) (empty : c.a.q.previous = 0) :
    ∃ u v, Segment rights c.base t (chooseEvents c) u ∧ ScanRun rights c (c.base+90) (initial c.a.q) u v ∧
      At c s v (c.base+90) ∧ Collected c.a (view v.mem) := by
  obtain ⟨u,ran,entry,pre⟩ := choose e h empty
  obtain ⟨v,scan,atV,_,away,count,items⟩ :=
    invokeScan e entry (.inl rfl) (.inl rfl) pre.inputs pre.transfer
  exact ⟨u,v,ran,scan,atV,pre.scanned e.geometry away count items⟩

end Libp2p.FanoutList.X86_64
