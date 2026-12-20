import Models.MplexFrameX86_64Events
import Proofs.MplexFrameX86_64Scratch

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem getLength (e : Boundary rights c s)
    (h : At c s t (c.base+27))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (val4 : (view t.mem).read64 (c.a.input) = word (offset c.a.q))
    (val6 : (view t.mem).read64 (c.a.input+16) = c.a.q.length) :
    ∃ u, Segment rights c.base t (getLengthEvents c) u ∧ At c s u (c.base+54) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+48) (word (offset c.a.q))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.r8 = word (offset c.a.q) ∧
      u.regs.r9 = c.a.q.length ∧
      u.regs.r10 = (((1#64) <<< 20) + 1) := by
  have image := loaded e h.frame
  have ok5 := (e.reads (c.a.input) (.inr (.inl .selected)))
  have get5 : peek t.mem (c.a.input) = word (offset c.a.q) := by
    rw [readView]
    exact val4
  have ok6 := (e.writes (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  let m6 := poke t.mem (c.frame+48) (word (offset c.a.q))
  have fr6 : Same c s m6 := Same.writeAt e h.frame (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have image6 := loaded e fr6
  have ok7 := (e.reads (c.a.input+16) (.inr (.inl .length)))
  have get7 : peek m6 (c.a.input+16) = c.a.q.length := by
    rw [readView]
    simp only [m6,writeView]
    rw [Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry .length hy)))]
    exact val6
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m6] at image in0 in1 ok5 get5 ok6 image6 ok7 get7
  let path : List (Fin 194) := [5, 6, 7, 8, 9, 10]
  have run : Located c.base t path ∧ trace t path = (getLengthEvents c) ∧ (∀ o ∈ (getLengthEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getLengthEvents,m6,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,image6,ok7,get7]
  let u := roll t path
  have raw : u.mem = m6 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getLengthEvents,m6,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,image6,ok7,get7]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+48) (word (offset c.a.q))) := by
    rw [raw]
    simp only [m6,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (word (offset c.a.q)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr6,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getLengthEvents,m6,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,image6,ok7,get7]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getLengthEvents,m6,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,image6,ok7,get7] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getLengthEvents,m6,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,image6,ok7,get7]


theorem getID (e : Boundary rights c s)
    (h : At c s t (c.base+63))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (in4 : t.regs.r8 = word (offset c.a.q))
    (in5 : t.regs.r9 = c.a.q.length)
    (val11 : (view t.mem).read64 (c.a.input+8) = c.a.q.header) :
    ∃ u, Segment rights c.base t (getIDEvents c) u ∧ At c s u (c.base+71) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.r8 = word (offset c.a.q) ∧
      u.regs.r9 = c.a.q.length ∧
      u.regs.r10 = (c.a.q.header >>> 31) := by
  have image := loaded e h.frame
  have ok13 := (e.reads (c.a.input+8) (.inr (.inl .header)))
  have get13 : peek t.mem (c.a.input+8) = c.a.q.header := by
    rw [readView]
    exact val11
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1 in4 in5 ok13 get13
  let path : List (Fin 194) := [13, 14]
  have run : Located c.base t path ∧ trace t path = (getIDEvents c) ∧ (∀ o ∈ (getIDEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getIDEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok13,get13]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getIDEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok13,get13]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getIDEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok13,get13]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getIDEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok13,get13] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getIDEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok13,get13]


theorem getFlag (e : Boundary rights c s)
    (h : At c s t (c.base+81))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (in4 : t.regs.r8 = word (offset c.a.q))
    (in5 : t.regs.r9 = c.a.q.length)
    (val14 : (view t.mem).read64 (c.a.input+8) = c.a.q.header) :
    ∃ u, Segment rights c.base t (getFlagEvents c) u ∧ At c s u (c.base+89) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.r8 = word (offset c.a.q) ∧
      u.regs.r9 = c.a.q.length ∧
      u.regs.r10 = (c.a.q.header &&& 7) := by
  have image := loaded e h.frame
  have ok17 := (e.reads (c.a.input+8) (.inr (.inl .header)))
  have get17 : peek t.mem (c.a.input+8) = c.a.q.header := by
    rw [readView]
    exact val14
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1 in4 in5 ok17 get17
  let path : List (Fin 194) := [17, 18]
  have run : Located c.base t path ∧ trace t path = (getFlagEvents c) ∧ (∀ o ∈ (getFlagEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok17,get17]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok17,get17]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok17,get17]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok17,get17] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok17,get17]


theorem initFrame (e : Boundary rights c s)
    (h : At c s t (c.base+99))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (in4 : t.regs.r8 = word (offset c.a.q))
    (in5 : t.regs.r9 = c.a.q.length)
    (in6 : t.regs.r10 = x) :
    ∃ u, Segment rights c.base t (initFrameEvents c) u ∧ At c s u (c.base+137) ∧
      (view u.mem) = ((((view t.mem).write64 (c.a.connection+1472) (c.a.q.length)).write64 (c.a.connection+1464) ((-1#64))).write64 (c.a.connection+1480) ((0#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r10 = x := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok22 := (e.writes (c.a.connection+1472) (.inr (.field (i:=1472) (by decide))))
  let m22 := poke t.mem (c.a.connection+1472) (c.a.q.length)
  have fr22 : Same c s m22 := Same.writeAt e h.frame (.inr (.field (i:=1472) (by decide))) _
  have image22 := loaded e fr22
  have ok24 := (e.writes (c.a.connection+1464) (.inr (.field (i:=1464) (by decide))))
  let m24 := poke m22 (c.a.connection+1464) ((-1#64))
  have fr24 : Same c s m24 := Same.writeAt e fr22 (.inr (.field (i:=1464) (by decide))) _
  have image24 := loaded e fr24
  have ok26 := (e.writes (c.a.connection+1480) (.inr (.field (i:=1480) (by decide))))
  let m26 := poke m24 (c.a.connection+1480) ((0#64))
  have fr26 : Same c s m26 := Same.writeAt e fr24 (.inr (.field (i:=1480) (by decide))) _
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m22,m24,m26] at image in0 in1 in4 in5 in6 ok22 image22 ok24 image24 ok26
  let path : List (Fin 194) := [21, 22, 23, 24, 25, 26]
  have run : Located c.base t path ∧ trace t path = (initFrameEvents c) ∧ (∀ o ∈ (initFrameEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      initFrameEvents,m22,m24,m26,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,in6,ok22,image22,ok24,image24,ok26]
  let u := roll t path
  have raw : u.mem = m26 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      initFrameEvents,m22,m24,m26,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,in6,ok22,image22,ok24,image24,ok26]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.a.connection+1472) (c.a.q.length)).write64 (c.a.connection+1464) ((-1#64))).write64 (c.a.connection+1480) ((0#64))) := by
    rw [raw]
    simp only [m22,m24,m26,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1480) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1480) (by decide)) hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1464) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1464) (by decide)) hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1472) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1472) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr26,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      initFrameEvents,m22,m24,m26,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,in6,ok22,image22,ok24,image24,ok26]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      initFrameEvents,m22,m24,m26,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,in6,ok22,image22,ok24,image24,ok26] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      initFrameEvents,m22,m24,m26,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,in6,ok22,image22,ok24,image24,ok26]


theorem findArgs (e : Boundary rights c s)
    (h : At c s t (c.base+137))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (in4 : t.regs.r8 = c.a.connection)
    (in6 : t.regs.r10 = x)
    (fit1520 : ∀ y, covers (c.a.connection+1520) 8 y → covers c.a.state c.a.extent y)
    (val23 : (view t.mem).read64 (c.a.connection+1520) = y)
    (val25 : (view t.mem).read64 (c.a.input+8) = c.a.q.header) :
    ∃ u, Segment rights c.base t (findArgsEvents c) u ∧ At c s u (c.base+181) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+64) (y)).write64 (c.frame+72) ((c.a.q.header >>> 3))).write64 (c.frame+80) ((x &&& 1))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+64 ∧
      u.regs.rdx = c.frame+88 := by
  have image := loaded e h.frame
  have ok27 := (e.reads (c.a.connection+1520) (.inr (.inl (.stateWord fit1520))))
  have get27 : peek t.mem (c.a.connection+1520) = y := by
    rw [readView]
    exact val23
  have ok28 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m28 := poke t.mem (c.frame+64) (y)
  have fr28 : Same c s m28 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image28 := loaded e fr28
  have ok29 := (e.reads (c.a.input+8) (.inr (.inl .header)))
  have get29 : peek m28 (c.a.input+8) = c.a.q.header := by
    rw [readView]
    simp only [m28,writeView]
    rw [Unchanged.whole (p:=c.a.input+8) (keepStore _ _ (p:=c.frame+64) (fun y hx hy => e.stackApart y (e.slot _ ⟨64,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry .header hy)))]
    exact val25
  have ok31 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m31 := poke m28 (c.frame+72) ((c.a.q.header >>> 3))
  have fr31 : Same c s m31 := Same.writeAt e fr28 (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image31 := loaded e fr31
  have ok33 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m33 := poke m31 (c.frame+80) ((x &&& 1))
  have fr33 : Same c s m33 := Same.writeAt e fr31 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  have image33 := loaded e fr33
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m28,m31,m33] at image in0 in1 in4 in6 ok27 get27 ok28 image28 ok29 get29 ok31 image31 ok33 image33
  let path : List (Fin 194) := [27, 28, 29, 30, 31, 32, 33, 34, 35]
  have run : Located c.base t path ∧ trace t path = (findArgsEvents c) ∧ (∀ o ∈ (findArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,m28,m31,m33,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in6,ok27,get27,ok28,image28,ok29,get29,ok31,image31,ok33,image33]
  let u := roll t path
  have raw : u.mem = m33 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,m28,m31,m33,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in6,ok27,get27,ok28,image28,ok29,get29,ok31,image31,ok33,image33]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+64) (y)).write64 (c.frame+72) ((c.a.q.header >>> 3))).write64 (c.frame+80) ((x &&& 1))) := by
    rw [raw]
    simp only [m28,m31,m33,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (y)) 72 (by decide) (by decide) (by decide) ((c.a.q.header >>> 3))) 80 (by decide) (by decide) (by decide) ((x &&& 1)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr33,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,m28,m31,m33,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in6,ok27,get27,ok28,image28,ok29,get29,ok31,image31,ok33,image33]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,m28,m31,m33,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in6,ok27,get27,ok28,image28,ok29,get29,ok31,image31,ok33,image33] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,m28,m31,m33,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in6,ok27,get27,ok28,image28,ok29,get29,ok31,image31,ok33,image33]


end Libp2p.MplexFrame.X86_64
