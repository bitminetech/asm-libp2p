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


theorem selectStream (e : Boundary rights c s)
    (h : At c s t (c.base+478))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (in4 : t.regs.r8 = c.a.connection)
    (val90 : (view t.mem).read64 (c.frame+88) = lookup c.a.q)
    (val93 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment rights c.base t (selectStreamEvents c) u ∧ At c s u (c.base+519) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = c.a.row := by
  have addr : lookup c.a.q + c.a.state = c.a.row := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok98 := (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get98 : peek t.mem (c.frame+88) = lookup c.a.q := by
    rw [readView]
    exact val90
  have ok99 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m99 := poke t.mem (c.frame+64) (lookup c.a.q)
  have fr99 : Same c s m99 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image99 := loaded e fr99
  have ok101 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get101 : peek m99 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m99,writeView]
    rw [savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val93
  have ok102 := (e.writes (c.frame+240) (.inl ⟨240,by decide,by decide,by decide,rfl⟩))
  let m102 := poke m99 (c.frame+240) (word (offset c.a.q))
  have fr102 : Same c s m102 := Same.writeAt e fr99 (.inl ⟨240,by decide,by decide,by decide,rfl⟩) _
  have image102 := loaded e fr102
  have ok104 := (e.writes (c.frame+248) (.inl ⟨248,by decide,by decide,by decide,rfl⟩))
  let m104 := poke m102 (c.frame+248) ((1#64))
  have fr104 : Same c s m104 := Same.writeAt e fr102 (.inl ⟨248,by decide,by decide,by decide,rfl⟩) _
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m99,m102,m104] at image in0 in3 in4 ok98 get98 ok99 image99 ok101 get101 ok102 image102 ok104
  let path : List (Fin 194) := [98, 99, 100, 101, 102, 103, 104]
  have run : Located c.base t path ∧ trace t path = (selectStreamEvents c) ∧ (∀ o ∈ (selectStreamEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectStreamEvents,m99,m102,m104,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok98,get98,ok99,image99,ok101,get101,ok102,image102,ok104]
  let u := roll t path
  have raw : u.mem = m104 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectStreamEvents,m99,m102,m104,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok98,get98,ok99,image99,ok101,get101,ok102,image102,ok104]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) := by
    rw [raw]
    simp only [m99,m102,m104,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (lookup c.a.q)) 240 (by decide) (by decide) (by decide) (word (offset c.a.q))) 248 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr104,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectStreamEvents,m99,m102,m104,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok98,get98,ok99,image99,ok101,get101,ok102,image102,ok104]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectStreamEvents,m99,m102,m104,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok98,get98,ok99,image99,ok101,get101,ok102,image102,ok104] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectStreamEvents,m99,m102,m104,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok98,get98,ok99,image99,ok101,get101,ok102,image102,ok104]


theorem setHandle (e : Boundary rights c s)
    (h : At c s t (c.base+519))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = c.a.row)
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val97 : (view t.mem).read64 (c.a.row) = y)
    (fit1480 : ∀ y, covers (c.a.connection+1480) 8 y → covers c.a.state c.a.extent y)
    (val103 : (view t.mem).read64 (c.a.connection+1480) = v) :
    ∃ u, Segment rights c.base t (setHandleEvents c) u ∧ At c s u (c.base+559) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = c.a.row ∧
      u.regs.r10 = v := by
  have image := loaded e h.frame
  have ok105 := (e.reads (c.a.row) (.inr (.inl (.stateWord fit0))))
  have get105 : peek t.mem (c.a.row) = y := by
    rw [readView]
    exact val97
  have ok108 := (e.writes (c.frame+224) (.inl ⟨224,by decide,by decide,by decide,rfl⟩))
  let m108 := poke t.mem (c.frame+224) (((y <<< 32) ||| x))
  have fr108 : Same c s m108 := Same.writeAt e h.frame (.inl ⟨224,by decide,by decide,by decide,rfl⟩) _
  have image108 := loaded e fr108
  have ok110 := (e.writes (c.frame+232) (.inl ⟨232,by decide,by decide,by decide,rfl⟩))
  let m110 := poke m108 (c.frame+232) ((7#64))
  have fr110 : Same c s m110 := Same.writeAt e fr108 (.inl ⟨232,by decide,by decide,by decide,rfl⟩) _
  have image110 := loaded e fr110
  have ok111 := (e.reads (c.a.connection+1480) (.inr (.inl (.stateWord fit1480))))
  have get111 : peek m110 (c.a.connection+1480) = v := by
    rw [readView]
    simp only [m108,m110,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+232) (fun y hx hy => e.stackApart y (e.slot _ ⟨232,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy))), Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+224) (fun y hx hy => e.stackApart y (e.slot _ ⟨224,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy)))]
    exact val103
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m108,m110] at image in0 in3 in4 in5 ok105 get105 ok108 image108 ok110 image110 ok111 get111
  let path : List (Fin 194) := [105, 106, 107, 108, 109, 110, 111]
  have run : Located c.base t path ∧ trace t path = (setHandleEvents c) ∧ (∀ o ∈ (setHandleEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHandleEvents,m108,m110,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok105,get105,ok108,image108,ok110,image110,ok111,get111]
  let u := roll t path
  have raw : u.mem = m110 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHandleEvents,m108,m110,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok105,get105,ok108,image108,ok110,image110,ok111,get111]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) := by
    rw [raw]
    simp only [m108,m110,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 224 (by decide) (by decide) (by decide) (((y <<< 32) ||| x))) 232 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr110,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHandleEvents,m108,m110,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok105,get105,ok108,image108,ok110,image110,ok111,get111]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHandleEvents,m108,m110,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok105,get105,ok108,image108,ok110,image110,ok111,get111] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHandleEvents,m108,m110,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok105,get105,ok108,image108,ok110,image110,ok111,get111]


theorem setRelease (e : Boundary rights c s)
    (h : At c s t (c.base+569))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = v)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = c.a.row)
    (fit312 : ∀ y, covers (c.a.row+312) 8 y → covers c.a.state c.a.extent y)
    (val107 : (view t.mem).read64 (c.a.row+312) = x)
    (fit288 : ∀ y, covers (c.a.row+288) 8 y → covers c.a.state c.a.extent y)
    (val109 : (view t.mem).read64 (c.a.row+288) = y) :
    ∃ u, Segment rights c.base t (setReleaseEvents c) u ∧ At c s u (c.base+601) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row ∧
      u.regs.r8 = c.a.connection := by
  have image := loaded e h.frame
  have ok114 := (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m114 := poke t.mem (c.frame+88) (v)
  have fr114 : Same c s m114 := Same.writeAt e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image114 := loaded e fr114
  have ok116 := (e.reads (c.a.row+312) (.inr (.inl (.stateWord fit312))))
  have get116 : peek m114 (c.a.row+312) = x := by
    rw [readView]
    simp only [m114,writeView]
    rw [Unchanged.whole (p:=c.a.row+312) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit312) hy)))]
    exact val107
  have ok117 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m117 := poke m114 (c.frame+72) (x)
  have fr117 : Same c s m117 := Same.writeAt e fr114 (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image117 := loaded e fr117
  have ok118 := (e.reads (c.a.row+288) (.inr (.inl (.stateWord fit288))))
  have get118 : peek m117 (c.a.row+288) = y := by
    rw [readView]
    simp only [m114,m117,writeView]
    rw [Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy))), Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy)))]
    exact val109
  have ok119 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m119 := poke m117 (c.frame+80) (y)
  have fr119 : Same c s m119 := Same.writeAt e fr117 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m114,m117,m119] at image in0 in3 in4 in5 ok114 image114 ok116 get116 ok117 image117 ok118 get118 ok119
  let path : List (Fin 194) := [114, 115, 116, 117, 118, 119]
  have run : Located c.base t path ∧ trace t path = (setReleaseEvents c) ∧ (∀ o ∈ (setReleaseEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setReleaseEvents,m114,m117,m119,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok114,image114,ok116,get116,ok117,image117,ok118,get118,ok119]
  let u := roll t path
  have raw : u.mem = m119 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setReleaseEvents,m114,m117,m119,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok114,image114,ok116,get116,ok117,image117,ok118,get118,ok119]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) := by
    rw [raw]
    simp only [m114,m117,m119,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (v)) 72 (by decide) (by decide) (by decide) (x)) 80 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr119,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setReleaseEvents,m114,m117,m119,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok114,image114,ok116,get116,ok117,image117,ok118,get118,ok119]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setReleaseEvents,m114,m117,m119,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok114,image114,ok116,get116,ok117,image117,ok118,get118,ok119] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setReleaseEvents,m114,m117,m119,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok114,image114,ok116,get116,ok117,image117,ok118,get118,ok119]


theorem copyConn (e : Boundary rights c s)
    (h : At c s t (c.base+601))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (in4 : t.regs.r8 = c.a.connection)
    (val111 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q))
    (fit1528 : ∀ y, covers (c.a.connection+1528) 8 y → covers c.a.state c.a.extent y)
    (val115 : (view t.mem).read64 (c.a.connection+1528) = c.a.q.finish.kill.free.live)
    (fit1544 : ∀ y, covers (c.a.connection+1544) 8 y → covers c.a.state c.a.extent y)
    (val117 : (view t.mem).read64 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor) :
    ∃ u, Segment rights c.base t (copyConnEvents c) u ∧ At c s u (c.base+653) ∧
      (view u.mem) = (((((view t.mem).write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row := by
  have image := loaded e h.frame
  have ok120 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get120 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val111
  have ok121 := (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m121 := poke t.mem (c.frame+96) (word (offset c.a.q))
  have fr121 : Same c s m121 := Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have image121 := loaded e fr121
  have ok123 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m123 := poke m121 (c.frame+104) ((word (offset c.a.q) + 1520))
  have fr123 : Same c s m123 := Same.writeAt e fr121 (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  have image123 := loaded e fr123
  have ok124 := (e.reads (c.a.connection+1528) (.inr (.inl (.stateWord fit1528))))
  have get124 : peek m123 (c.a.connection+1528) = c.a.q.finish.kill.free.live := by
    rw [readView]
    simp only [m121,m123,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy))), Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy)))]
    exact val115
  have ok125 := (e.writes (c.frame+176) (.inl ⟨176,by decide,by decide,by decide,rfl⟩))
  let m125 := poke m123 (c.frame+176) (c.a.q.finish.kill.free.live)
  have fr125 : Same c s m125 := Same.writeAt e fr123 (.inl ⟨176,by decide,by decide,by decide,rfl⟩) _
  have image125 := loaded e fr125
  have ok126 := (e.reads (c.a.connection+1544) (.inr (.inl (.stateWord fit1544))))
  have get126 : peek m125 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor := by
    rw [readView]
    simp only [m121,m123,m125,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+176) (fun y hx hy => e.stackApart y (e.slot _ ⟨176,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy)))]
    exact val117
  have ok127 := (e.writes (c.frame+184) (.inl ⟨184,by decide,by decide,by decide,rfl⟩))
  let m127 := poke m125 (c.frame+184) (c.a.q.finish.kill.free.cursor)
  have fr127 : Same c s m127 := Same.writeAt e fr125 (.inl ⟨184,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m121,m123,m125,m127] at image in0 in3 in4 ok120 get120 ok121 image121 ok123 image123 ok124 get124 ok125 image125 ok126 get126 ok127
  let path : List (Fin 194) := [120, 121, 122, 123, 124, 125, 126, 127]
  have run : Located c.base t path ∧ trace t path = (copyConnEvents c) ∧ (∀ o ∈ (copyConnEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyConnEvents,m121,m123,m125,m127,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok120,get120,ok121,image121,ok123,image123,ok124,get124,ok125,image125,ok126,get126,ok127]
  let u := roll t path
  have raw : u.mem = m127 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyConnEvents,m121,m123,m125,m127,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok120,get120,ok121,image121,ok123,image123,ok124,get124,ok125,image125,ok126,get126,ok127]
  have mem : (view u.mem) = (((((view t.mem).write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) := by
    rw [raw]
    simp only [m121,m123,m125,m127,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word (offset c.a.q))) 104 (by decide) (by decide) (by decide) ((word (offset c.a.q) + 1520))) 176 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.live)) 184 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.cursor))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr127,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyConnEvents,m121,m123,m125,m127,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok120,get120,ok121,image121,ok123,image123,ok124,get124,ok125,image125,ok126,get126,ok127]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyConnEvents,m121,m123,m125,m127,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok120,get120,ok121,image121,ok123,image123,ok124,get124,ok125,image125,ok126,get126,ok127] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyConnEvents,m121,m123,m125,m127,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok120,get120,ok121,image121,ok123,image123,ok124,get124,ok125,image125,ok126,get126,ok127]


end Libp2p.MplexFrame.X86_64
