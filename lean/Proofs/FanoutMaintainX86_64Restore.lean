import Proofs.FanoutMaintainX86_64Stop
import Requirements.FanoutMaintainX86_64Closing

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem finish (e : Boundary rights c s) {d : Nat} (h : At c s t (c.base+414) d)
    (data : Output c.a (byteView t.mem).read64 (byteView t.mem).read32) :
    ∃ u, Segment rights c.base t (restoreEvents c) u ∧ ABI s u ∧ u.regs.rax = 0 ∧ Same c s u.mem ∧
      Output c.a (byteView u.mem).read64 (byteView u.mem).read32 := by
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
  have rd := e.reads _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))
  have target := e.resume
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at ip stack live code old sp link rd target
  let path : List (Fin 100) := [97, 98, 99]
  have run : Located c.base t path ∧ trace t path = restoreEvents c ∧ (∀ o ∈ restoreEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      restoreEvents,zero,Regs.get,Value.writeView,Value.trunc,
      ip,stack,live,code,old,sp,link,rd,target]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      restoreEvents,zero,Regs.get,Value.writeView,Value.trunc,
      ip,stack,live,code,old,sp,link,rd,target]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),?_,?_,by rw [mem];exact h.frame,by rw [mem];exact data⟩
  · refine ⟨?_,?_,?_,?_⟩
    · rw [e.link];simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      restoreEvents,zero,Regs.get,Value.writeView,Value.trunc,
      ip,stack,live,code,old,sp,link,rd,target]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      restoreEvents,zero,Regs.get,Value.writeView,Value.trunc,
      ip,stack,live,code,old,sp,link,rd,target]
    · exact h.live
    · exact h.keep
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      restoreEvents,zero,Regs.get,Value.writeView,Value.trunc,
      ip,stack,live,code,old,sp,link,rd,target]

end Libp2p.FanoutMaintain.X86_64
