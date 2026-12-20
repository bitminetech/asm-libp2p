import Models.YamuxFrameX86_64Events
import Proofs.YamuxFrameX86_64Scratch

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem copyStream (e : Boundary rights c s)
    (h : At c s t (c.base+710))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (fit24 : ∀ y, covers (c.a.row+24) 8 y → covers c.a.state c.a.extent y)
    (val139 : (view t.mem).read64 (c.a.row+24) = c.a.q.finish.kill.reset.flags)
    (fit96 : ∀ y, covers (c.a.row+96) 8 y → covers c.a.state c.a.extent y)
    (val141 : (view t.mem).read64 (c.a.row+96) = c.a.q.finish.kill.free.tail)
    (fit104 : ∀ y, covers (c.a.row+104) 8 y → covers c.a.state c.a.extent y)
    (val143 : (view t.mem).read64 (c.a.row+104) = c.a.q.finish.kill.free.bytes)
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val145 : (view t.mem).read64 (c.a.row) = x) :
    ∃ u, Segment rights c.base t (copyStreamEvents c) u ∧ At c s u (c.base+780) ∧
      (view u.mem) = ((((((view t.mem).write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row := by
  have image := loaded e h.frame
  have ok147 := (e.reads (c.a.row+24) (.inr (.inl (.stateWord fit24))))
  have get147 : peek t.mem (c.a.row+24) = c.a.q.finish.kill.reset.flags := by
    rw [readView]
    exact val139
  have ok148 := (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m148 := poke t.mem (c.frame+128) (c.a.q.finish.kill.reset.flags)
  have fr148 : Same c s m148 := Same.writeAt e h.frame (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  have image148 := loaded e fr148
  have ok149 := (e.reads (c.a.row+96) (.inr (.inl (.stateWord fit96))))
  have get149 : peek m148 (c.a.row+96) = c.a.q.finish.kill.free.tail := by
    rw [readView]
    simp only [m148,writeView]
    rw [Unchanged.whole (p:=c.a.row+96) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit96) hy)))]
    exact val141
  have ok150 := (e.writes (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  let m150 := poke m148 (c.frame+136) (c.a.q.finish.kill.free.tail)
  have fr150 : Same c s m150 := Same.writeAt e fr148 (.inl ⟨136,by decide,by decide,by decide,rfl⟩) _
  have image150 := loaded e fr150
  have ok151 := (e.reads (c.a.row+104) (.inr (.inl (.stateWord fit104))))
  have get151 : peek m150 (c.a.row+104) = c.a.q.finish.kill.free.bytes := by
    rw [readView]
    simp only [m148,m150,writeView]
    rw [Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy))), Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy)))]
    exact val143
  have ok152 := (e.writes (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  let m152 := poke m150 (c.frame+144) (c.a.q.finish.kill.free.bytes)
  have fr152 : Same c s m152 := Same.writeAt e fr150 (.inl ⟨144,by decide,by decide,by decide,rfl⟩) _
  have image152 := loaded e fr152
  have ok153 := (e.reads (c.a.row) (.inr (.inl (.stateWord fit0))))
  have get153 : peek m152 (c.a.row) = x := by
    rw [readView]
    simp only [m148,m150,m152,writeView]
    rw [Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+144) (fun y hx hy => e.stackApart y (e.slot _ ⟨144,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy)))]
    exact val145
  have ok156 := (e.writes (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  let m156 := poke m152 (c.frame+152) (((x <<< 32) >>> 32))
  have fr156 : Same c s m156 := Same.writeAt e fr152 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) _
  have image156 := loaded e fr156
  have ok158 := (e.writes (c.frame+192) (.inl ⟨192,by decide,by decide,by decide,rfl⟩))
  let m158 := poke m156 (c.frame+192) ((-1#64))
  have fr158 : Same c s m158 := Same.writeAt e fr156 (.inl ⟨192,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m148,m150,m152,m156,m158] at image in0 in3 ok147 get147 ok148 image148 ok149 get149 ok150 image150 ok151 get151 ok152 image152 ok153 get153 ok156 image156 ok158
  let path : List (Fin 262) := [147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158]
  have run : Located c.base t path ∧ trace t path = (copyStreamEvents c) ∧ (∀ o ∈ (copyStreamEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyStreamEvents,m148,m150,m152,m156,m158,
      h.ipAt,h.stack,h.live,image,in0,in3,ok147,get147,ok148,image148,ok149,get149,ok150,image150,ok151,get151,ok152,image152,ok153,get153,ok156,image156,ok158]
  let u := roll t path
  have raw : u.mem = m158 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyStreamEvents,m148,m150,m152,m156,m158,
      h.ipAt,h.stack,h.live,image,in0,in3,ok147,get147,ok148,image148,ok149,get149,ok150,image150,ok151,get151,ok152,image152,ok153,get153,ok156,image156,ok158]
  have mem : (view u.mem) = ((((((view t.mem).write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) := by
    rw [raw]
    simp only [m148,m150,m152,m156,m158,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 128 (by decide) (by decide) (by decide) (c.a.q.finish.kill.reset.flags)) 136 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.tail)) 144 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.bytes)) 152 (by decide) (by decide) (by decide) (((x <<< 32) >>> 32))) 192 (by decide) (by decide) (by decide) ((-1#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr158,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyStreamEvents,m148,m150,m152,m156,m158,
      h.ipAt,h.stack,h.live,image,in0,in3,ok147,get147,ok148,image148,ok149,get149,ok150,image150,ok151,get151,ok152,image152,ok153,get153,ok156,image156,ok158]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyStreamEvents,m148,m150,m152,m156,m158,
      h.ipAt,h.stack,h.live,image,in0,in3,ok147,get147,ok148,image148,ok149,get149,ok150,image150,ok151,get151,ok152,image152,ok153,get153,ok156,image156,ok158] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyStreamEvents,m148,m150,m152,m156,m158,
      h.ipAt,h.stack,h.live,image,in0,in3,ok147,get147,ok148,image148,ok149,get149,ok150,image150,ok151,get151,ok152,image152,ok153,get153,ok156,image156,ok158]


theorem loadPrev (e : Boundary rights c s)
    (h : At c s t (c.base+780))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (fit120 : ∀ y, covers (c.a.row+120) 8 y → covers c.a.state c.a.extent y)
    (val151 : (view t.mem).read64 (c.a.row+120) = c.a.q.finish.kill.free.prev)
    (fit1312 : ∀ y, covers (c.a.state+1312) 8 y → covers c.a.state c.a.extent y)
    (val153 : (view t.mem).read64 (c.a.state+1312) = word c.a.q.finish.kill.free.streams) :
    ∃ u, Segment rights c.base t (loadPrevEvents c) u ∧ At c s u (c.base+799) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row ∧
      u.regs.r9 = word c.a.q.finish.kill.free.streams ∧
      u.regs.r11 = c.a.q.finish.kill.free.prev := by
  have image := loaded e h.frame
  have ok159 := (e.reads (c.a.row+120) (.inr (.inl (.stateWord fit120))))
  have get159 : peek t.mem (c.a.row+120) = c.a.q.finish.kill.free.prev := by
    rw [readView]
    exact val151
  have ok160 := (e.writes (c.frame+168) (.inl ⟨168,by decide,by decide,by decide,rfl⟩))
  let m160 := poke t.mem (c.frame+168) (c.a.q.finish.kill.free.prev)
  have fr160 : Same c s m160 := Same.writeAt e h.frame (.inl ⟨168,by decide,by decide,by decide,rfl⟩) _
  have image160 := loaded e fr160
  have ok161 := (e.reads (c.a.state+1312) (.inr (.inl (.stateWord fit1312))))
  have get161 : peek m160 (c.a.state+1312) = word c.a.q.finish.kill.free.streams := by
    rw [readView]
    simp only [m160,writeView]
    rw [Unchanged.whole (p:=c.a.state+1312) (keepStore _ _ (p:=c.frame+168) (fun y hx hy => e.stackApart y (e.slot _ ⟨168,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1312) hy)))]
    exact val153
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m160] at image in0 in3 ok159 get159 ok160 image160 ok161 get161
  let path : List (Fin 262) := [159, 160, 161]
  have run : Located c.base t path ∧ trace t path = (loadPrevEvents c) ∧ (∀ o ∈ (loadPrevEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadPrevEvents,m160,
      h.ipAt,h.stack,h.live,image,in0,in3,ok159,get159,ok160,image160,ok161,get161]
  let u := roll t path
  have raw : u.mem = m160 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadPrevEvents,m160,
      h.ipAt,h.stack,h.live,image,in0,in3,ok159,get159,ok160,image160,ok161,get161]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) := by
    rw [raw]
    simp only [m160,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 168 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.prev))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr160,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadPrevEvents,m160,
      h.ipAt,h.stack,h.live,image,in0,in3,ok159,get159,ok160,image160,ok161,get161]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadPrevEvents,m160,
      h.ipAt,h.stack,h.live,image,in0,in3,ok159,get159,ok160,image160,ok161,get161] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadPrevEvents,m160,
      h.ipAt,h.stack,h.live,image,in0,in3,ok159,get159,ok160,image160,ok161,get161]


theorem linkPrev (e : Boundary rights c s)
    (h : At c s t (c.base+805))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (in5 : t.regs.r9 = word c.a.q.finish.kill.free.streams)
    (in7 : t.regs.r11 = c.a.q.finish.kill.free.prev) :
    ∃ u, Segment rights c.base t (linkPrevEvents c) u ∧ At c s u (c.base+828) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row ∧
      u.regs.r9 = word c.a.q.finish.kill.free.streams := by
  have image := loaded e h.frame
  have ok168 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m168 := poke t.mem (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))
  have fr168 : Same c s m168 := Same.writeAt e h.frame (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m168] at image in0 in3 in5 in7 ok168
  let path : List (Fin 262) := [164, 165, 166, 167, 168]
  have run : Located c.base t path ∧ trace t path = (linkPrevEvents c) ∧ (∀ o ∈ (linkPrevEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkPrevEvents,m168,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok168]
  let u := roll t path
  have raw : u.mem = m168 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkPrevEvents,m168,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok168]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) := by
    rw [raw]
    simp only [m168,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr168,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkPrevEvents,m168,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok168]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkPrevEvents,m168,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok168] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkPrevEvents,m168,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok168]


theorem loadNext (e : Boundary rights c s)
    (h : At c s t (c.base+828))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (in5 : t.regs.r9 = word c.a.q.finish.kill.free.streams)
    (fit112 : ∀ y, covers (c.a.row+112) 8 y → covers c.a.state c.a.extent y)
    (val161 : (view t.mem).read64 (c.a.row+112) = c.a.q.finish.kill.free.next) :
    ∃ u, Segment rights c.base t (loadNextEvents c) u ∧ At c s u (c.base+852) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row ∧
      u.regs.r9 = word c.a.q.finish.kill.free.streams ∧
      u.regs.r11 = c.a.q.finish.kill.free.next := by
  have image := loaded e h.frame
  have ok169 := (e.reads (c.a.row+112) (.inr (.inl (.stateWord fit112))))
  have get169 : peek t.mem (c.a.row+112) = c.a.q.finish.kill.free.next := by
    rw [readView]
    exact val161
  have ok170 := (e.writes (c.frame+160) (.inl ⟨160,by decide,by decide,by decide,rfl⟩))
  let m170 := poke t.mem (c.frame+160) (c.a.q.finish.kill.free.next)
  have fr170 : Same c s m170 := Same.writeAt e h.frame (.inl ⟨160,by decide,by decide,by decide,rfl⟩) _
  have image170 := loaded e fr170
  have ok172 := (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m172 := poke m170 (c.frame+112) ((0#64))
  have fr172 : Same c s m172 := Same.writeAt e fr170 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m170,m172] at image in0 in3 in5 ok169 get169 ok170 image170 ok172
  let path : List (Fin 262) := [169, 170, 171, 172]
  have run : Located c.base t path ∧ trace t path = (loadNextEvents c) ∧ (∀ o ∈ (loadNextEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadNextEvents,m170,m172,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok169,get169,ok170,image170,ok172]
  let u := roll t path
  have raw : u.mem = m172 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadNextEvents,m170,m172,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok169,get169,ok170,image170,ok172]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) := by
    rw [raw]
    simp only [m170,m172,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 160 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.next)) 112 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr172,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadNextEvents,m170,m172,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok169,get169,ok170,image170,ok172]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadNextEvents,m170,m172,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok169,get169,ok170,image170,ok172] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadNextEvents,m170,m172,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok169,get169,ok170,image170,ok172]


theorem linkNext (e : Boundary rights c s)
    (h : At c s t (c.base+858))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (in5 : t.regs.r9 = word c.a.q.finish.kill.free.streams)
    (in7 : t.regs.r11 = c.a.q.finish.kill.free.next) :
    ∃ u, Segment rights c.base t (linkNextEvents c) u ∧ At c s u (c.base+881) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row := by
  have image := loaded e h.frame
  have ok179 := (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m179 := poke t.mem (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))
  have fr179 : Same c s m179 := Same.writeAt e h.frame (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m179] at image in0 in3 in5 in7 ok179
  let path : List (Fin 262) := [175, 176, 177, 178, 179]
  have run : Located c.base t path ∧ trace t path = (linkNextEvents c) ∧ (∀ o ∈ (linkNextEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkNextEvents,m179,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok179]
  let u := roll t path
  have raw : u.mem = m179 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkNextEvents,m179,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok179]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) := by
    rw [raw]
    simp only [m179,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 112 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr179,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkNextEvents,m179,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok179]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkNextEvents,m179,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok179] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkNextEvents,m179,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok179]


end Libp2p.YamuxFrame.X86_64
