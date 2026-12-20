import Models.RpcSubX86_64Updates
import Proofs.RpcSubX86_64Scratch

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem dropSubscriber (e : Boundary rights c s)
    (h : At c s t (c.base+1099))
    (in1 : t.regs.rsi = x)
    (in6 : t.regs.r10 = y)
    (fit225 : c.a.readWord (x+312))
    (val215 : (view t.mem).read64 (x+312) = v)
    (fit227 : c.a.editWord (x+312)) :
    ∃ u, Segment rights c.base t (dropSubscriberEvents c x) u ∧ At c s u (c.base+1117) ∧
      (view u.mem) = ((view t.mem).write64 (x+312) ((v - 1))) ∧
      u.regs.rsi = x ∧
      u.regs.r9 = (v - 1) ∧
      u.regs.r10 = y := by
  have image := loaded e h.frame
  have ok225 := (e.reads (x+312) (.inr (.inl fit225)))
  have get225 : peek t.mem (x+312) = v := by
    rw [readView]
    exact val215
  have ok227 := (e.writes (x+312) (.inr fit227))
  let m227 := poke t.mem (x+312) ((v - 1))
  have fr227 : Same c s m227 := Same.writeAt e h.frame (.inr fit227) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m227] at image in1 in6 ok225 get225 ok227
  let path : List (Fin 239) := [225, 226, 227]
  have run : Located c.base t path ∧ trace t path = (dropSubscriberEvents c x) ∧ (∀ o ∈ (dropSubscriberEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropSubscriberEvents,m227,
      h.ipAt,h.stack,h.live,image,in1,in6,ok225,get225,ok227]
  let u := roll t path
  have raw : u.mem = m227 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropSubscriberEvents,m227,
      h.ipAt,h.stack,h.live,image,in1,in6,ok225,get225,ok227]
  have mem : (view u.mem) = ((view t.mem).write64 (x+312) ((v - 1))) := by
    rw [raw]
    simp only [m227,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+312) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit227 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr227,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropSubscriberEvents,m227,
      h.ipAt,h.stack,h.live,image,in1,in6,ok225,get225,ok227]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropSubscriberEvents,m227,
      h.ipAt,h.stack,h.live,image,in1,in6,ok225,get225,ok227] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropSubscriberEvents,m227,
      h.ipAt,h.stack,h.live,image,in1,in6,ok225,get225,ok227]


theorem checkUnused (e : Boundary rights c s) (peers fanout flags mesh : Word)
    (h : At c s t (c.base+1117))
    (in1 : t.regs.rsi = x)
    (in5 : t.regs.r9 = peers)
    (in6 : t.regs.r10 = fanout)
    (fit228 : c.a.readWord (x+8))
    (val218 : (view t.mem).read64 (x+8) = flags)
    (fit229 : c.a.readWord (x+288))
    (val219 : (view t.mem).read64 (x+288) = mesh) :
    ∃ u, Segment rights c.base t (checkUnusedEvents c x) u ∧ At c s u (c.base+1137) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rsi = x ∧
      u.regs.r8 = (((flags ||| mesh) ||| fanout) ||| peers) := by
  have image := loaded e h.frame
  have ok228 := (e.reads (x+8) (.inr (.inl fit228)))
  have get228 : peek t.mem (x+8) = flags := by
    rw [readView]
    exact val218
  have ok229 := (e.reads (x+288) (.inr (.inl fit229)))
  have get229 : peek t.mem (x+288) = mesh := by
    rw [readView]
    exact val219
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in1 in5 in6 ok228 get228 ok229 get229
  let path : List (Fin 239) := [228, 229, 230, 231, 232]
  have run : Located c.base t path ∧ trace t path = (checkUnusedEvents c x) ∧ (∀ o ∈ (checkUnusedEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkUnusedEvents,
      h.ipAt,h.stack,h.live,image,in1,in5,in6,ok228,get228,ok229,get229]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkUnusedEvents,
      h.ipAt,h.stack,h.live,image,in1,in5,in6,ok228,get228,ok229,get229]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkUnusedEvents,
      h.ipAt,h.stack,h.live,image,in1,in5,in6,ok228,get228,ok229,get229]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkUnusedEvents,
      h.ipAt,h.stack,h.live,image,in1,in5,in6,ok228,get228,ok229,get229] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkUnusedEvents,
      h.ipAt,h.stack,h.live,image,in1,in5,in6,ok228,get228,ok229,get229]


theorem release (e : Boundary rights c s)
    (h : At c s t (c.base+1143))
    (in1 : t.regs.rsi = x)
    (in4 : t.regs.r8 = 0#64)
    (fit235 : c.a.editWord (x)) :
    ∃ u, Segment rights c.base t (releaseEvents c x) u ∧ At c s u (c.base+1146) ∧
      (view u.mem) = ((view t.mem).write64 (x) (0#64)) := by
  have image := loaded e h.frame
  have ok235 := (e.writes (x) (.inr fit235))
  let m235 := poke t.mem (x) (0#64)
  have fr235 : Same c s m235 := Same.writeAt e h.frame (.inr fit235) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m235] at image in1 in4 ok235
  let path : List (Fin 239) := [235]
  have run : Located c.base t path ∧ trace t path = (releaseEvents c x) ∧ (∀ o ∈ (releaseEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseEvents,m235,
      h.ipAt,h.stack,h.live,image,in1,in4,ok235]
  let u := roll t path
  have raw : u.mem = m235 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseEvents,m235,
      h.ipAt,h.stack,h.live,image,in1,in4,ok235]
  have mem : (view u.mem) = ((view t.mem).write64 (x) (0#64)) := by
    rw [raw]
    simp only [m235,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit235 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr235,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseEvents,m235,
      h.ipAt,h.stack,h.live,image,in1,in4,ok235]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseEvents,m235,
      h.ipAt,h.stack,h.live,image,in1,in4,ok235] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseEvents,m235,
      h.ipAt,h.stack,h.live,image,in1,in4,ok235]


end Libp2p.RpcSub.X86_64
