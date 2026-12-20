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


theorem copyStream (e : Boundary rights c s)
    (h : At c s t (c.base+653))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (fit24 : ∀ y, covers (c.a.row+24) 8 y → covers c.a.state c.a.extent y)
    (val119 : (view t.mem).read64 (c.a.row+24) = c.a.q.finish.kill.reset.flags)
    (fit96 : ∀ y, covers (c.a.row+96) 8 y → covers c.a.state c.a.extent y)
    (val121 : (view t.mem).read64 (c.a.row+96) = c.a.q.finish.kill.free.tail)
    (fit104 : ∀ y, covers (c.a.row+104) 8 y → covers c.a.state c.a.extent y)
    (val123 : (view t.mem).read64 (c.a.row+104) = c.a.q.finish.kill.free.bytes)
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val125 : (view t.mem).read64 (c.a.row) = x) :
    ∃ u, Segment rights c.base t (copyStreamEvents c) u ∧ At c s u (c.base+723) ∧
      (view u.mem) = ((((((view t.mem).write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row := by
  have image := loaded e h.frame
  have ok128 := (e.reads (c.a.row+24) (.inr (.inl (.stateWord fit24))))
  have get128 : peek t.mem (c.a.row+24) = c.a.q.finish.kill.reset.flags := by
    rw [readView]
    exact val119
  have ok129 := (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m129 := poke t.mem (c.frame+128) (c.a.q.finish.kill.reset.flags)
  have fr129 : Same c s m129 := Same.writeAt e h.frame (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  have image129 := loaded e fr129
  have ok130 := (e.reads (c.a.row+96) (.inr (.inl (.stateWord fit96))))
  have get130 : peek m129 (c.a.row+96) = c.a.q.finish.kill.free.tail := by
    rw [readView]
    simp only [m129,writeView]
    rw [Unchanged.whole (p:=c.a.row+96) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit96) hy)))]
    exact val121
  have ok131 := (e.writes (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  let m131 := poke m129 (c.frame+136) (c.a.q.finish.kill.free.tail)
  have fr131 : Same c s m131 := Same.writeAt e fr129 (.inl ⟨136,by decide,by decide,by decide,rfl⟩) _
  have image131 := loaded e fr131
  have ok132 := (e.reads (c.a.row+104) (.inr (.inl (.stateWord fit104))))
  have get132 : peek m131 (c.a.row+104) = c.a.q.finish.kill.free.bytes := by
    rw [readView]
    simp only [m129,m131,writeView]
    rw [Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy))), Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy)))]
    exact val123
  have ok133 := (e.writes (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  let m133 := poke m131 (c.frame+144) (c.a.q.finish.kill.free.bytes)
  have fr133 : Same c s m133 := Same.writeAt e fr131 (.inl ⟨144,by decide,by decide,by decide,rfl⟩) _
  have image133 := loaded e fr133
  have ok134 := (e.reads (c.a.row) (.inr (.inl (.stateWord fit0))))
  have get134 : peek m133 (c.a.row) = x := by
    rw [readView]
    simp only [m129,m131,m133,writeView]
    rw [Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+144) (fun y hx hy => e.stackApart y (e.slot _ ⟨144,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy)))]
    exact val125
  have ok137 := (e.writes (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  let m137 := poke m133 (c.frame+152) (((x <<< 32) >>> 32))
  have fr137 : Same c s m137 := Same.writeAt e fr133 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) _
  have image137 := loaded e fr137
  have ok139 := (e.writes (c.frame+192) (.inl ⟨192,by decide,by decide,by decide,rfl⟩))
  let m139 := poke m137 (c.frame+192) ((-1#64))
  have fr139 : Same c s m139 := Same.writeAt e fr137 (.inl ⟨192,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m129,m131,m133,m137,m139] at image in0 in3 ok128 get128 ok129 image129 ok130 get130 ok131 image131 ok132 get132 ok133 image133 ok134 get134 ok137 image137 ok139
  let path : List (Fin 194) := [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139]
  have run : Located c.base t path ∧ trace t path = (copyStreamEvents c) ∧ (∀ o ∈ (copyStreamEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyStreamEvents,m129,m131,m133,m137,m139,
      h.ipAt,h.stack,h.live,image,in0,in3,ok128,get128,ok129,image129,ok130,get130,ok131,image131,ok132,get132,ok133,image133,ok134,get134,ok137,image137,ok139]
  let u := roll t path
  have raw : u.mem = m139 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyStreamEvents,m129,m131,m133,m137,m139,
      h.ipAt,h.stack,h.live,image,in0,in3,ok128,get128,ok129,image129,ok130,get130,ok131,image131,ok132,get132,ok133,image133,ok134,get134,ok137,image137,ok139]
  have mem : (view u.mem) = ((((((view t.mem).write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) := by
    rw [raw]
    simp only [m129,m131,m133,m137,m139,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 128 (by decide) (by decide) (by decide) (c.a.q.finish.kill.reset.flags)) 136 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.tail)) 144 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.bytes)) 152 (by decide) (by decide) (by decide) (((x <<< 32) >>> 32))) 192 (by decide) (by decide) (by decide) ((-1#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr139,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyStreamEvents,m129,m131,m133,m137,m139,
      h.ipAt,h.stack,h.live,image,in0,in3,ok128,get128,ok129,image129,ok130,get130,ok131,image131,ok132,get132,ok133,image133,ok134,get134,ok137,image137,ok139]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyStreamEvents,m129,m131,m133,m137,m139,
      h.ipAt,h.stack,h.live,image,in0,in3,ok128,get128,ok129,image129,ok130,get130,ok131,image131,ok132,get132,ok133,image133,ok134,get134,ok137,image137,ok139] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyStreamEvents,m129,m131,m133,m137,m139,
      h.ipAt,h.stack,h.live,image,in0,in3,ok128,get128,ok129,image129,ok130,get130,ok131,image131,ok132,get132,ok133,image133,ok134,get134,ok137,image137,ok139]


theorem loadPrev (e : Boundary rights c s)
    (h : At c s t (c.base+723))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (fit120 : ∀ y, covers (c.a.row+120) 8 y → covers c.a.state c.a.extent y)
    (val131 : (view t.mem).read64 (c.a.row+120) = c.a.q.finish.kill.free.prev)
    (fit1312 : ∀ y, covers (c.a.state+1312) 8 y → covers c.a.state c.a.extent y)
    (val133 : (view t.mem).read64 (c.a.state+1312) = word c.a.q.finish.kill.free.streams) :
    ∃ u, Segment rights c.base t (loadPrevEvents c) u ∧ At c s u (c.base+742) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row ∧
      u.regs.r9 = word c.a.q.finish.kill.free.streams ∧
      u.regs.r11 = c.a.q.finish.kill.free.prev := by
  have image := loaded e h.frame
  have ok140 := (e.reads (c.a.row+120) (.inr (.inl (.stateWord fit120))))
  have get140 : peek t.mem (c.a.row+120) = c.a.q.finish.kill.free.prev := by
    rw [readView]
    exact val131
  have ok141 := (e.writes (c.frame+168) (.inl ⟨168,by decide,by decide,by decide,rfl⟩))
  let m141 := poke t.mem (c.frame+168) (c.a.q.finish.kill.free.prev)
  have fr141 : Same c s m141 := Same.writeAt e h.frame (.inl ⟨168,by decide,by decide,by decide,rfl⟩) _
  have image141 := loaded e fr141
  have ok142 := (e.reads (c.a.state+1312) (.inr (.inl (.stateWord fit1312))))
  have get142 : peek m141 (c.a.state+1312) = word c.a.q.finish.kill.free.streams := by
    rw [readView]
    simp only [m141,writeView]
    rw [Unchanged.whole (p:=c.a.state+1312) (keepStore _ _ (p:=c.frame+168) (fun y hx hy => e.stackApart y (e.slot _ ⟨168,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1312) hy)))]
    exact val133
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m141] at image in0 in3 ok140 get140 ok141 image141 ok142 get142
  let path : List (Fin 194) := [140, 141, 142]
  have run : Located c.base t path ∧ trace t path = (loadPrevEvents c) ∧ (∀ o ∈ (loadPrevEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadPrevEvents,m141,
      h.ipAt,h.stack,h.live,image,in0,in3,ok140,get140,ok141,image141,ok142,get142]
  let u := roll t path
  have raw : u.mem = m141 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadPrevEvents,m141,
      h.ipAt,h.stack,h.live,image,in0,in3,ok140,get140,ok141,image141,ok142,get142]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) := by
    rw [raw]
    simp only [m141,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 168 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.prev))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr141,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadPrevEvents,m141,
      h.ipAt,h.stack,h.live,image,in0,in3,ok140,get140,ok141,image141,ok142,get142]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadPrevEvents,m141,
      h.ipAt,h.stack,h.live,image,in0,in3,ok140,get140,ok141,image141,ok142,get142] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadPrevEvents,m141,
      h.ipAt,h.stack,h.live,image,in0,in3,ok140,get140,ok141,image141,ok142,get142]


theorem linkPrev (e : Boundary rights c s)
    (h : At c s t (c.base+748))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (in5 : t.regs.r9 = word c.a.q.finish.kill.free.streams)
    (in7 : t.regs.r11 = c.a.q.finish.kill.free.prev) :
    ∃ u, Segment rights c.base t (linkPrevEvents c) u ∧ At c s u (c.base+771) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row ∧
      u.regs.r9 = word c.a.q.finish.kill.free.streams := by
  have image := loaded e h.frame
  have ok149 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m149 := poke t.mem (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))
  have fr149 : Same c s m149 := Same.writeAt e h.frame (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m149] at image in0 in3 in5 in7 ok149
  let path : List (Fin 194) := [145, 146, 147, 148, 149]
  have run : Located c.base t path ∧ trace t path = (linkPrevEvents c) ∧ (∀ o ∈ (linkPrevEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkPrevEvents,m149,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok149]
  let u := roll t path
  have raw : u.mem = m149 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkPrevEvents,m149,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok149]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) := by
    rw [raw]
    simp only [m149,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr149,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkPrevEvents,m149,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok149]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkPrevEvents,m149,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok149] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkPrevEvents,m149,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok149]


theorem loadNext (e : Boundary rights c s)
    (h : At c s t (c.base+771))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (in5 : t.regs.r9 = word c.a.q.finish.kill.free.streams)
    (fit112 : ∀ y, covers (c.a.row+112) 8 y → covers c.a.state c.a.extent y)
    (val141 : (view t.mem).read64 (c.a.row+112) = c.a.q.finish.kill.free.next) :
    ∃ u, Segment rights c.base t (loadNextEvents c) u ∧ At c s u (c.base+795) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row ∧
      u.regs.r9 = word c.a.q.finish.kill.free.streams ∧
      u.regs.r11 = c.a.q.finish.kill.free.next := by
  have image := loaded e h.frame
  have ok150 := (e.reads (c.a.row+112) (.inr (.inl (.stateWord fit112))))
  have get150 : peek t.mem (c.a.row+112) = c.a.q.finish.kill.free.next := by
    rw [readView]
    exact val141
  have ok151 := (e.writes (c.frame+160) (.inl ⟨160,by decide,by decide,by decide,rfl⟩))
  let m151 := poke t.mem (c.frame+160) (c.a.q.finish.kill.free.next)
  have fr151 : Same c s m151 := Same.writeAt e h.frame (.inl ⟨160,by decide,by decide,by decide,rfl⟩) _
  have image151 := loaded e fr151
  have ok153 := (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m153 := poke m151 (c.frame+112) ((0#64))
  have fr153 : Same c s m153 := Same.writeAt e fr151 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m151,m153] at image in0 in3 in5 ok150 get150 ok151 image151 ok153
  let path : List (Fin 194) := [150, 151, 152, 153]
  have run : Located c.base t path ∧ trace t path = (loadNextEvents c) ∧ (∀ o ∈ (loadNextEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadNextEvents,m151,m153,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok150,get150,ok151,image151,ok153]
  let u := roll t path
  have raw : u.mem = m153 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadNextEvents,m151,m153,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok150,get150,ok151,image151,ok153]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) := by
    rw [raw]
    simp only [m151,m153,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 160 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.next)) 112 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr153,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadNextEvents,m151,m153,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok150,get150,ok151,image151,ok153]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadNextEvents,m151,m153,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok150,get150,ok151,image151,ok153] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadNextEvents,m151,m153,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,ok150,get150,ok151,image151,ok153]


theorem linkNext (e : Boundary rights c s)
    (h : At c s t (c.base+801))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (in5 : t.regs.r9 = word c.a.q.finish.kill.free.streams)
    (in7 : t.regs.r11 = c.a.q.finish.kill.free.next) :
    ∃ u, Segment rights c.base t (linkNextEvents c) u ∧ At c s u (c.base+824) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row := by
  have image := loaded e h.frame
  have ok160 := (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m160 := poke t.mem (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))
  have fr160 : Same c s m160 := Same.writeAt e h.frame (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m160] at image in0 in3 in5 in7 ok160
  let path : List (Fin 194) := [156, 157, 158, 159, 160]
  have run : Located c.base t path ∧ trace t path = (linkNextEvents c) ∧ (∀ o ∈ (linkNextEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkNextEvents,m160,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok160]
  let u := roll t path
  have raw : u.mem = m160 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkNextEvents,m160,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok160]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) := by
    rw [raw]
    simp only [m160,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 112 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr160,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkNextEvents,m160,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok160]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkNextEvents,m160,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok160] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      linkNextEvents,m160,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok160]


end Libp2p.MplexFrame.X86_64
