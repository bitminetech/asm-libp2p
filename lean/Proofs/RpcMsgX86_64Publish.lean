import Models.RpcMsgX86_64ExtraEvents
import Proofs.RpcMsgX86_64Scratch

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem padding (e : Boundary rights c s)
    (h : At c s t (c.base+1146))
    (in4 : t.regs.r8 = x)
    (in6 : t.regs.r10 = y)
    (fit235 : c.a.editWord (((y + x) - 8))) :
    ∃ u, Segment rights c.base t (paddingEvents c x y) u ∧ At c s u (c.base+1163) ∧
      (view u.mem) = ((view t.mem).write64 (((y + x) - 8)) ((0#64))) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok235 := (e.writes (((y + x) - 8)) (.inr fit235))
  let m235 := poke t.mem (((y + x) - 8)) ((0#64))
  have fr235 : Same c s m235 := Same.writeAt e h.frame (.inr fit235) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m235] at image in4 in6 ok235
  let path : List (Fin 250) := [232, 233, 234, 235]
  have run : Located c.base t path ∧ trace t path = (paddingEvents c x y) ∧ (∀ o ∈ (paddingEvents c x y), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      paddingEvents,m235,
      h.ipAt,h.stack,h.live,image,in4,in6,ok235]
  let u := roll t path
  have raw : u.mem = m235 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      paddingEvents,m235,
      h.ipAt,h.stack,h.live,image,in4,in6,ok235]
  have mem : (view u.mem) = ((view t.mem).write64 (((y + x) - 8)) ((0#64))) := by
    rw [raw]
    simp only [m235,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=((y + x) - 8)) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit235 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr235,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      paddingEvents,m235,
      h.ipAt,h.stack,h.live,image,in4,in6,ok235]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      paddingEvents,m235,
      h.ipAt,h.stack,h.live,image,in4,in6,ok235] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      paddingEvents,m235,
      h.ipAt,h.stack,h.live,image,in4,in6,ok235]


theorem nameStart (e : Boundary rights c s)
    (h : At c s t (c.base+1163))
    (in4 : t.regs.r8 = x)
    (val231 : (view t.mem).read64 (c.frame+128) = y) :
    ∃ u, Segment rights c.base t (nameStartEvents c) u ∧ At c s u (c.base+1186) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = c.frame+208 ∧
      u.regs.r9 = (x + 56) ∧
      u.regs.r10 = y := by
  have image := loaded e h.frame
  have ok239 := (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get239 : peek t.mem (c.frame+128) = y := by
    rw [readView]
    exact val231
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok239 get239
  let path : List (Fin 250) := [236, 237, 238, 239]
  have run : Located c.base t path ∧ trace t path = (nameStartEvents c) ∧ (∀ o ∈ (nameStartEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nameStartEvents,
      h.ipAt,h.stack,h.live,image,in4,ok239,get239]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nameStartEvents,
      h.ipAt,h.stack,h.live,image,in4,ok239,get239]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nameStartEvents,
      h.ipAt,h.stack,h.live,image,in4,ok239,get239]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nameStartEvents,
      h.ipAt,h.stack,h.live,image,in4,ok239,get239] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nameStartEvents,
      h.ipAt,h.stack,h.live,image,in4,ok239,get239]


end Libp2p.RpcMsg.X86_64
