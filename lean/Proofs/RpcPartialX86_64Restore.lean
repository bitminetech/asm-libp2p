import Proofs.RpcPartialX86_64Enter
import Requirements.RpcPartialX86_64Closing

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem finish (e : Boundary rights c s) (h : At c s t (c.base+1009)) :
    ∃ u, Segment rights c.base t (restoreEvents c) u ∧ ABI s u ∧ u.regs.rax = 0 ∧
      Same c s u.mem ∧ (view u.mem) = (view t.mem) := by
  have ip := h.ipAt
  have stack := h.stack
  have live := h.live
  have code := loaded e h.frame
  have old := e.link
  have sp := e.sp
  have eq : Unchanged (view s.mem) (view t.mem) c.stack 8 := fun x hx =>
    h.frame x fun hw => e.returnApart x hw hx
  have link : peek t.mem c.stack = c.caller := by
    rw [readView,eq.whole,← readView,← sp]
    exact old
  have rd := e.reads _ (.inr (.inr rfl))
  have target := e.resume
  simp [word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at ip stack live code old sp link rd target
  let path : List (Fin 205) := [202, 203, 204]
  have run : Located c.base t path ∧ trace t path = restoreEvents c ∧ (∀ o ∈ restoreEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      restoreEvents,zero,Regs.get,Value.writeView,Value.trunc,
      ip,stack,live,code,old,sp,link,rd,target]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      restoreEvents,zero,Regs.get,Value.writeView,Value.trunc,
      ip,stack,live,code,old,sp,link,rd,target]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_,by rw [mem];exact h.frame,by rw [mem]⟩
  · refine ⟨?_,?_,h.live,congrArg Prod.fst h.keep,congrArg Prod.snd h.keep⟩ <;> simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      restoreEvents,zero,Regs.get,Value.writeView,Value.trunc,
      ip,stack,live,code,old,sp,link,rd,target]
    rw [← sp];exact old.symm
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      restoreEvents,zero,Regs.get,Value.writeView,Value.trunc,
      ip,stack,live,code,old,sp,link,rd,target]

theorem shortReturn (e : Boundary rights c s) (h : At c s t (c.base+1016)) (status : t.regs.rax = 1#64) :
    ∃ u, Segment rights c.base t (shortEvents c) u ∧ ABI s u ∧ u.regs.rax = 1 ∧
      Same c s u.mem ∧ (view u.mem) = (view t.mem) := by
  have ip := h.ipAt
  have stack := h.stack
  have live := h.live
  have code := loaded e h.frame
  have old := e.link
  have sp := e.sp
  have eq : Unchanged (view s.mem) (view t.mem) c.stack 8 := fun x hx =>
    h.frame x fun hw => e.returnApart x hw hx
  have link : peek t.mem c.stack = c.caller := by
    rw [readView,eq.whole,← readView,← sp]
    exact old
  have rd := e.reads _ (.inr (.inr rfl))
  have target := e.resume
  simp [word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at ip stack live code old sp link rd target
  let path : List (Fin 205) := [203, 204]
  have run : Located c.base t path ∧ trace t path = shortEvents c ∧ (∀ o ∈ shortEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      shortEvents,zero,Regs.get,Value.writeView,Value.trunc,
      status,ip,stack,live,code,old,sp,link,rd,target]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      shortEvents,zero,Regs.get,Value.writeView,Value.trunc,
      status,ip,stack,live,code,old,sp,link,rd,target]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_,by rw [mem];exact h.frame,by rw [mem]⟩
  · refine ⟨?_,?_,h.live,congrArg Prod.fst h.keep,congrArg Prod.snd h.keep⟩ <;> simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      shortEvents,zero,Regs.get,Value.writeView,Value.trunc,
      status,ip,stack,live,code,old,sp,link,rd,target]
    rw [← sp];exact old.symm
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      shortEvents,zero,Regs.get,Value.writeView,Value.trunc,
      status,ip,stack,live,code,old,sp,link,rd,target]

end Libp2p.RpcPartial.X86_64
