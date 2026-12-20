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


theorem selectStream (e : Boundary rights c s)
    (h : At c s t (c.base+531))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (in4 : t.regs.r8 = c.a.connection)
    (val109 : (view t.mem).read64 (c.frame+88) = lookup c.a.q)
    (val112 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment rights c.base t (selectStreamEvents c) u ∧ At c s u (c.base+572) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = c.a.row := by
  have addr : lookup c.a.q + c.a.state = c.a.row := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok116 := (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get116 : peek t.mem (c.frame+88) = lookup c.a.q := by
    rw [readView]
    exact val109
  have ok117 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m117 := poke t.mem (c.frame+64) (lookup c.a.q)
  have fr117 : Same c s m117 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image117 := loaded e fr117
  have ok119 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get119 : peek m117 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m117,writeView]
    rw [savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val112
  have ok120 := (e.writes (c.frame+240) (.inl ⟨240,by decide,by decide,by decide,rfl⟩))
  let m120 := poke m117 (c.frame+240) (word (offset c.a.q))
  have fr120 : Same c s m120 := Same.writeAt e fr117 (.inl ⟨240,by decide,by decide,by decide,rfl⟩) _
  have image120 := loaded e fr120
  have ok122 := (e.writes (c.frame+248) (.inl ⟨248,by decide,by decide,by decide,rfl⟩))
  let m122 := poke m120 (c.frame+248) ((1#64))
  have fr122 : Same c s m122 := Same.writeAt e fr120 (.inl ⟨248,by decide,by decide,by decide,rfl⟩) _
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m117,m120,m122] at image in0 in3 in4 ok116 get116 ok117 image117 ok119 get119 ok120 image120 ok122
  let path : List (Fin 262) := [116, 117, 118, 119, 120, 121, 122]
  have run : Located c.base t path ∧ trace t path = (selectStreamEvents c) ∧ (∀ o ∈ (selectStreamEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectStreamEvents,m117,m120,m122,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok116,get116,ok117,image117,ok119,get119,ok120,image120,ok122]
  let u := roll t path
  have raw : u.mem = m122 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectStreamEvents,m117,m120,m122,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok116,get116,ok117,image117,ok119,get119,ok120,image120,ok122]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) := by
    rw [raw]
    simp only [m117,m120,m122,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (lookup c.a.q)) 240 (by decide) (by decide) (by decide) (word (offset c.a.q))) 248 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr122,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectStreamEvents,m117,m120,m122,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok116,get116,ok117,image117,ok119,get119,ok120,image120,ok122]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectStreamEvents,m117,m120,m122,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok116,get116,ok117,image117,ok119,get119,ok120,image120,ok122] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectStreamEvents,m117,m120,m122,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok116,get116,ok117,image117,ok119,get119,ok120,image120,ok122]


theorem setHandle (e : Boundary rights c s)
    (h : At c s t (c.base+572))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = c.a.row)
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val116 : (view t.mem).read64 (c.a.row) = y)
    (fit1480 : ∀ y, covers (c.a.connection+1480) 8 y → covers c.a.state c.a.extent y)
    (val122 : (view t.mem).read64 (c.a.connection+1480) = v) :
    ∃ u, Segment rights c.base t (setHandleEvents c) u ∧ At c s u (c.base+616) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = c.a.row ∧
      u.regs.r10 = (v &&& 8) := by
  have image := loaded e h.frame
  have ok123 := (e.reads (c.a.row) (.inr (.inl (.stateWord fit0))))
  have get123 : peek t.mem (c.a.row) = y := by
    rw [readView]
    exact val116
  have ok126 := (e.writes (c.frame+224) (.inl ⟨224,by decide,by decide,by decide,rfl⟩))
  let m126 := poke t.mem (c.frame+224) (((y <<< 32) ||| x))
  have fr126 : Same c s m126 := Same.writeAt e h.frame (.inl ⟨224,by decide,by decide,by decide,rfl⟩) _
  have image126 := loaded e fr126
  have ok128 := (e.writes (c.frame+232) (.inl ⟨232,by decide,by decide,by decide,rfl⟩))
  let m128 := poke m126 (c.frame+232) ((7#64))
  have fr128 : Same c s m128 := Same.writeAt e fr126 (.inl ⟨232,by decide,by decide,by decide,rfl⟩) _
  have image128 := loaded e fr128
  have ok129 := (e.reads (c.a.connection+1480) (.inr (.inl (.stateWord fit1480))))
  have get129 : peek m128 (c.a.connection+1480) = v := by
    rw [readView]
    simp only [m126,m128,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+232) (fun y hx hy => e.stackApart y (e.slot _ ⟨232,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy))), Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+224) (fun y hx hy => e.stackApart y (e.slot _ ⟨224,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy)))]
    exact val122
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m126,m128] at image in0 in3 in4 in5 ok123 get123 ok126 image126 ok128 image128 ok129 get129
  let path : List (Fin 262) := [123, 124, 125, 126, 127, 128, 129, 130]
  have run : Located c.base t path ∧ trace t path = (setHandleEvents c) ∧ (∀ o ∈ (setHandleEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHandleEvents,m126,m128,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok123,get123,ok126,image126,ok128,image128,ok129,get129]
  let u := roll t path
  have raw : u.mem = m128 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHandleEvents,m126,m128,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok123,get123,ok126,image126,ok128,image128,ok129,get129]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) := by
    rw [raw]
    simp only [m126,m128,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 224 (by decide) (by decide) (by decide) (((y <<< 32) ||| x))) 232 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr128,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHandleEvents,m126,m128,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok123,get123,ok126,image126,ok128,image128,ok129,get129]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHandleEvents,m126,m128,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok123,get123,ok126,image126,ok128,image128,ok129,get129] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHandleEvents,m126,m128,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok123,get123,ok126,image126,ok128,image128,ok129,get129]


theorem setRelease (e : Boundary rights c s)
    (h : At c s t (c.base+626))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = v)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = c.a.row)
    (fit312 : ∀ y, covers (c.a.row+312) 8 y → covers c.a.state c.a.extent y)
    (val127 : (view t.mem).read64 (c.a.row+312) = x)
    (fit288 : ∀ y, covers (c.a.row+288) 8 y → covers c.a.state c.a.extent y)
    (val129 : (view t.mem).read64 (c.a.row+288) = y) :
    ∃ u, Segment rights c.base t (setReleaseEvents c) u ∧ At c s u (c.base+658) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row ∧
      u.regs.r8 = c.a.connection := by
  have image := loaded e h.frame
  have ok133 := (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m133 := poke t.mem (c.frame+88) (v)
  have fr133 : Same c s m133 := Same.writeAt e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image133 := loaded e fr133
  have ok135 := (e.reads (c.a.row+312) (.inr (.inl (.stateWord fit312))))
  have get135 : peek m133 (c.a.row+312) = x := by
    rw [readView]
    simp only [m133,writeView]
    rw [Unchanged.whole (p:=c.a.row+312) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit312) hy)))]
    exact val127
  have ok136 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m136 := poke m133 (c.frame+72) (x)
  have fr136 : Same c s m136 := Same.writeAt e fr133 (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image136 := loaded e fr136
  have ok137 := (e.reads (c.a.row+288) (.inr (.inl (.stateWord fit288))))
  have get137 : peek m136 (c.a.row+288) = y := by
    rw [readView]
    simp only [m133,m136,writeView]
    rw [Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy))), Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy)))]
    exact val129
  have ok138 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m138 := poke m136 (c.frame+80) (y)
  have fr138 : Same c s m138 := Same.writeAt e fr136 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m133,m136,m138] at image in0 in3 in4 in5 ok133 image133 ok135 get135 ok136 image136 ok137 get137 ok138
  let path : List (Fin 262) := [133, 134, 135, 136, 137, 138]
  have run : Located c.base t path ∧ trace t path = (setReleaseEvents c) ∧ (∀ o ∈ (setReleaseEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setReleaseEvents,m133,m136,m138,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok133,image133,ok135,get135,ok136,image136,ok137,get137,ok138]
  let u := roll t path
  have raw : u.mem = m138 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setReleaseEvents,m133,m136,m138,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok133,image133,ok135,get135,ok136,image136,ok137,get137,ok138]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) := by
    rw [raw]
    simp only [m133,m136,m138,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (v)) 72 (by decide) (by decide) (by decide) (x)) 80 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr138,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setReleaseEvents,m133,m136,m138,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok133,image133,ok135,get135,ok136,image136,ok137,get137,ok138]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setReleaseEvents,m133,m136,m138,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok133,image133,ok135,get135,ok136,image136,ok137,get137,ok138] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setReleaseEvents,m133,m136,m138,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok133,image133,ok135,get135,ok136,image136,ok137,get137,ok138]


theorem copyConn (e : Boundary rights c s)
    (h : At c s t (c.base+658))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (in4 : t.regs.r8 = c.a.connection)
    (val131 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q))
    (fit1528 : ∀ y, covers (c.a.connection+1528) 8 y → covers c.a.state c.a.extent y)
    (val135 : (view t.mem).read64 (c.a.connection+1528) = c.a.q.finish.kill.free.live)
    (fit1544 : ∀ y, covers (c.a.connection+1544) 8 y → covers c.a.state c.a.extent y)
    (val137 : (view t.mem).read64 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor) :
    ∃ u, Segment rights c.base t (copyConnEvents c) u ∧ At c s u (c.base+710) ∧
      (view u.mem) = (((((view t.mem).write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row := by
  have image := loaded e h.frame
  have ok139 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get139 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val131
  have ok140 := (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m140 := poke t.mem (c.frame+96) (word (offset c.a.q))
  have fr140 : Same c s m140 := Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have image140 := loaded e fr140
  have ok142 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m142 := poke m140 (c.frame+104) ((word (offset c.a.q) + 1520))
  have fr142 : Same c s m142 := Same.writeAt e fr140 (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  have image142 := loaded e fr142
  have ok143 := (e.reads (c.a.connection+1528) (.inr (.inl (.stateWord fit1528))))
  have get143 : peek m142 (c.a.connection+1528) = c.a.q.finish.kill.free.live := by
    rw [readView]
    simp only [m140,m142,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy))), Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy)))]
    exact val135
  have ok144 := (e.writes (c.frame+176) (.inl ⟨176,by decide,by decide,by decide,rfl⟩))
  let m144 := poke m142 (c.frame+176) (c.a.q.finish.kill.free.live)
  have fr144 : Same c s m144 := Same.writeAt e fr142 (.inl ⟨176,by decide,by decide,by decide,rfl⟩) _
  have image144 := loaded e fr144
  have ok145 := (e.reads (c.a.connection+1544) (.inr (.inl (.stateWord fit1544))))
  have get145 : peek m144 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor := by
    rw [readView]
    simp only [m140,m142,m144,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+176) (fun y hx hy => e.stackApart y (e.slot _ ⟨176,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy)))]
    exact val137
  have ok146 := (e.writes (c.frame+184) (.inl ⟨184,by decide,by decide,by decide,rfl⟩))
  let m146 := poke m144 (c.frame+184) (c.a.q.finish.kill.free.cursor)
  have fr146 : Same c s m146 := Same.writeAt e fr144 (.inl ⟨184,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m140,m142,m144,m146] at image in0 in3 in4 ok139 get139 ok140 image140 ok142 image142 ok143 get143 ok144 image144 ok145 get145 ok146
  let path : List (Fin 262) := [139, 140, 141, 142, 143, 144, 145, 146]
  have run : Located c.base t path ∧ trace t path = (copyConnEvents c) ∧ (∀ o ∈ (copyConnEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyConnEvents,m140,m142,m144,m146,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok139,get139,ok140,image140,ok142,image142,ok143,get143,ok144,image144,ok145,get145,ok146]
  let u := roll t path
  have raw : u.mem = m146 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyConnEvents,m140,m142,m144,m146,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok139,get139,ok140,image140,ok142,image142,ok143,get143,ok144,image144,ok145,get145,ok146]
  have mem : (view u.mem) = (((((view t.mem).write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) := by
    rw [raw]
    simp only [m140,m142,m144,m146,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word (offset c.a.q))) 104 (by decide) (by decide) (by decide) ((word (offset c.a.q) + 1520))) 176 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.live)) 184 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.cursor))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr146,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyConnEvents,m140,m142,m144,m146,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok139,get139,ok140,image140,ok142,image142,ok143,get143,ok144,image144,ok145,get145,ok146]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyConnEvents,m140,m142,m144,m146,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok139,get139,ok140,image140,ok142,image142,ok143,get143,ok144,image144,ok145,get145,ok146] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyConnEvents,m140,m142,m144,m146,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok139,get139,ok140,image140,ok142,image142,ok143,get143,ok144,image144,ok145,get145,ok146]


end Libp2p.YamuxFrame.X86_64
