import Proofs.CtlPruneX86_64Select

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

theorem invoke (e : Boundary rights c s) (h : Selected c s t pos i)
    (active : joined (c.a.q.row i)) :
    ∃ u, Segment rights c.base t (removeEvents c) u ∧ Removing c s u pos i := by
  have pc := h.ipAt
  rw [if_pos active] at pc
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have atopic := h.topic
  have loaded0 := loaded e h.frame
  have val16 := h.saved.request
  rw [← readView] at val16
  have grantval16 := (e.reads (c.frame+16) (.inl (.inl rfl)))
  have item1 : c.localWord (c.frame-8) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))))))
  let a1 := (view t.mem).write64 (c.frame-8) (c.base+409)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a (view t.mem) a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  let w1 := poke t.mem (c.frame-8) (c.base+409)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have allowed := e.writes _ (.inl item1)
  have callee := e.removePC
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at aipAt astack alive acell atopic loaded0 val16 grantval16 allowed callee
  let path : List (Fin 103) := [88, 89, 90, 91]
  have run : Located c.base t path ∧ trace t path = removeEvents c ∧ (∀ o ∈ removeEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      removeEvents,w1,
      aipAt,astack,alive,acell,atopic,loaded0,val16,grantval16,allowed,callee]
  let u := roll t path
  have mem : u.mem = w1 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      removeEvents,w1,
      aipAt,astack,alive,acell,atopic,loaded0,val16,grantval16,allowed,callee]
  have eq : (view u.mem) = a1 := by
    rw [mem]
    simp only [w1,a1,writeView]
  have saved : Slots c s a1 pos (fields c.a.q) (c.a.cell i) := h.saved.temp e item1 (tempret c) _
  have stack : u.regs.rsp = c.frame-8 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      removeEvents,w1,
      aipAt,astack,alive,acell,atopic,loaded0,val16,grantval16,allowed,callee]
  have link : ret u = c.base+409 := by rw [ret,mem,stack];exact localRead _ _ _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [mem];exact ok1,?_,by rw [eq];exact saved⟩,?_,stack,link,?_,?_,?_,?_,by rw [eq];exact still1⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      removeEvents,w1,
      aipAt,astack,alive,acell,atopic,loaded0,val16,grantval16,allowed,callee]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      removeEvents,w1,
      aipAt,astack,alive,acell,atopic,loaded0,val16,grantval16,allowed,callee] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      removeEvents,w1,
      aipAt,astack,alive,acell,atopic,loaded0,val16,grantval16,allowed,callee]

end Libp2p.CtlPrune.X86_64
