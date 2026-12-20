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


theorem getWindow (e : Boundary rights c s)
    (h : At c s t (c.base+487))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = c.a.row)
    (in6 : t.regs.r10 = amount c.a.q)
    (fit72 : ∀ y, covers (c.a.row+72) 8 y → covers c.a.state c.a.extent y)
    (val97 : (view t.mem).read64 (c.a.row+72) = c.a.q.receive) :
    ∃ u, Segment rights c.base t (getWindowEvents c) u ∧ At c s u (c.base+491) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r10 = amount c.a.q ∧
      u.regs.r11 = c.a.q.receive := by
  have image := loaded e h.frame
  have ok105 := (e.reads (c.a.row+72) (.inr (.inl (.stateWord fit72))))
  have get105 : peek t.mem (c.a.row+72) = c.a.q.receive := by
    rw [readView]
    exact val97
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 in4 in5 in6 ok105 get105
  let path : List (Fin 262) := [105]
  have run : Located c.base t path ∧ trace t path = (getWindowEvents c) ∧ (∀ o ∈ (getWindowEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getWindowEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,in6,ok105,get105]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getWindowEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,in6,ok105,get105]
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
      getWindowEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,in6,ok105,get105]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getWindowEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,in6,ok105,get105] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getWindowEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,in6,ok105,get105]


theorem setLength (e : Boundary rights c s)
    (h : At c s t (c.base+501))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (in4 : t.regs.r8 = c.a.connection)
    (in6 : t.regs.r10 = amount c.a.q) :
    ∃ u, Segment rights c.base t (setLengthEvents c) u ∧ At c s u (c.base+508) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1472) (amount c.a.q)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r10 = amount c.a.q := by
  have image := loaded e h.frame
  have ok109 := (e.writes (c.a.connection+1472) (.inr (.field (i:=1472) (by decide))))
  let m109 := poke t.mem (c.a.connection+1472) (amount c.a.q)
  have fr109 : Same c s m109 := Same.writeAt e h.frame (.inr (.field (i:=1472) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m109] at image in0 in3 in4 in6 ok109
  let path : List (Fin 262) := [109]
  have run : Located c.base t path ∧ trace t path = (setLengthEvents c) ∧ (∀ o ∈ (setLengthEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setLengthEvents,m109,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok109]
  let u := roll t path
  have raw : u.mem = m109 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setLengthEvents,m109,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok109]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1472) (amount c.a.q)) := by
    rw [raw]
    simp only [m109,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1472) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1472) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr109,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setLengthEvents,m109,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok109]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setLengthEvents,m109,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok109] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setLengthEvents,m109,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok109]


theorem addCredit (e : Boundary rights c s)
    (h : At c s t (c.base+520)) (valid : found c.a.q)
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = c.a.row)
    (in6 : t.regs.r10 = amount c.a.q)
    (fit64 : ∀ y, covers (c.a.row+64) 8 y → covers c.a.state c.a.extent y)
    (val105 : (view t.mem).read64 (c.a.row+64) = c.a.q.sent) :
    ∃ u, Segment rights c.base t (addCreditEvents c) u ∧ At c s u (c.base+531) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.row+64) ((c.a.q.sent + amount c.a.q))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection := by
  have image := loaded e h.frame
  have ok113 := (e.reads (c.a.row+64) (.inr (.inl (.stateWord fit64))))
  have get113 : peek t.mem (c.a.row+64) = c.a.q.sent := by
    rw [readView]
    exact val105
  have ok115 := (e.writes (c.a.row+64) (.inr (.send valid)))
  let m115 := poke t.mem (c.a.row+64) ((c.a.q.sent + amount c.a.q))
  have fr115 : Same c s m115 := Same.writeAt e h.frame (.inr (.send valid)) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m115] at image in0 in3 in4 in5 in6 ok113 get113 ok115
  let path : List (Fin 262) := [113, 114, 115]
  have run : Located c.base t path ∧ trace t path = (addCreditEvents c) ∧ (∀ o ∈ (addCreditEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addCreditEvents,m115,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,in6,ok113,get113,ok115]
  let u := roll t path
  have raw : u.mem = m115 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addCreditEvents,m115,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,in6,ok113,get113,ok115]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.row+64) ((c.a.q.sent + amount c.a.q))) := by
    rw [raw]
    simp only [m115,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    exact Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.row+64) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.send valid) hx))))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr115,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addCreditEvents,m115,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,in6,ok113,get113,ok115]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addCreditEvents,m115,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,in6,ok113,get113,ok115] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addCreditEvents,m115,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,in6,ok113,get113,ok115]


theorem finishArgs (e : Boundary rights c s)
    (h : At c s t (c.base+982))
    (in0 : t.regs.rdi = c.a.state) :
    ∃ u, Segment rights c.base t (finishArgsEvents c) u ∧ At c s u (c.base+992) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+64 ∧
      u.regs.rdx = c.a.actions := by
  have image := loaded e h.frame
  have ok202 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get202 : peek t.mem (c.frame+24) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 ok202 get202
  let path : List (Fin 262) := [201, 202]
  have run : Located c.base t path ∧ trace t path = (finishArgsEvents c) ∧ (∀ o ∈ (finishArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok202,get202]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok202,get202]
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
      finishArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok202,get202]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok202,get202] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok202,get202]


theorem failureArgs (e : Boundary rights c s)
    (h : At c s t (c.base+1229)) :
    ∃ u, Segment rights c.base t (failureArgsEvents c) u ∧ At c s u (c.base+1249) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.rdx = c.a.actions ∧
      u.regs.rcx = c.a.now := by
  have image := loaded e h.frame
  have ok254 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get254 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok255 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get255 : peek t.mem (c.frame+56) = c.a.input := by
    rw [readView]
    exact h.saved.input
  have ok256 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get256 : peek t.mem (c.frame+24) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  have ok257 := (e.reads (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have get257 : peek t.mem (c.frame+32) = c.a.now := by
    rw [readView]
    exact h.saved.time
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok254 get254 ok255 get255 ok256 get256 ok257 get257
  let path : List (Fin 262) := [254, 255, 256, 257]
  have run : Located c.base t path ∧ trace t path = (failureArgsEvents c) ∧ (∀ o ∈ (failureArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failureArgsEvents,
      h.ipAt,h.stack,h.live,image,ok254,get254,ok255,get255,ok256,get256,ok257,get257]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failureArgsEvents,
      h.ipAt,h.stack,h.live,image,ok254,get254,ok255,get255,ok256,get256,ok257,get257]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failureArgsEvents,
      h.ipAt,h.stack,h.live,image,ok254,get254,ok255,get255,ok256,get256,ok257,get257]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failureArgsEvents,
      h.ipAt,h.stack,h.live,image,ok254,get254,ok255,get255,ok256,get256,ok257,get257] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failureArgsEvents,
      h.ipAt,h.stack,h.live,image,ok254,get254,ok255,get255,ok256,get256,ok257,get257]


theorem dropIndex (e : Boundary rights c s)
    (h : At c s t (c.base+1002))
    (in4 : t.regs.r8 = c.a.connection) :
    ∃ u, Segment rights c.base t (dropIndexEvents c) u ∧ At c s u (c.base+1016) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1464) ((-1#64))) ∧
      u.regs.r8 = c.a.connection := by
  have image := loaded e h.frame
  have ok206 := (e.writes (c.a.connection+1464) (.inr (.field (i:=1464) (by decide))))
  let m206 := poke t.mem (c.a.connection+1464) ((-1#64))
  have fr206 : Same c s m206 := Same.writeAt e h.frame (.inr (.field (i:=1464) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m206] at image in4 ok206
  let path : List (Fin 262) := [205, 206]
  have run : Located c.base t path ∧ trace t path = (dropIndexEvents c) ∧ (∀ o ∈ (dropIndexEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropIndexEvents,m206,
      h.ipAt,h.stack,h.live,image,in4,ok206]
  let u := roll t path
  have raw : u.mem = m206 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropIndexEvents,m206,
      h.ipAt,h.stack,h.live,image,in4,ok206]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1464) ((-1#64))) := by
    rw [raw]
    simp only [m206,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1464) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1464) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr206,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropIndexEvents,m206,
      h.ipAt,h.stack,h.live,image,in4,ok206]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropIndexEvents,m206,
      h.ipAt,h.stack,h.live,image,in4,ok206] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropIndexEvents,m206,
      h.ipAt,h.stack,h.live,image,in4,ok206]


theorem getType (e : Boundary rights c s)
    (h : At c s t (c.base+1016))
    (in4 : t.regs.r8 = c.a.connection)
    (val199 : (view t.mem).read64 (c.frame+104) = kind c.a.q) :
    ∃ u, Segment rights c.base t (getTypeEvents c) u ∧ At c s u (c.base+1021) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r10 = kind c.a.q := by
  have image := loaded e h.frame
  have ok207 := (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get207 : peek t.mem (c.frame+104) = kind c.a.q := by
    rw [readView]
    exact val199
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok207 get207
  let path : List (Fin 262) := [207]
  have run : Located c.base t path ∧ trace t path = (getTypeEvents c) ∧ (∀ o ∈ (getTypeEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getTypeEvents,
      h.ipAt,h.stack,h.live,image,in4,ok207,get207]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getTypeEvents,
      h.ipAt,h.stack,h.live,image,in4,ok207,get207]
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
      getTypeEvents,
      h.ipAt,h.stack,h.live,image,in4,ok207,get207]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getTypeEvents,
      h.ipAt,h.stack,h.live,image,in4,ok207,get207] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getTypeEvents,
      h.ipAt,h.stack,h.live,image,in4,ok207,get207]


theorem dropLength (e : Boundary rights c s)
    (h : At c s t (c.base+1031))
    (in4 : t.regs.r8 = c.a.connection)
    (val201 : (view t.mem).read64 (c.frame+40) = amount c.a.q) :
    ∃ u, Segment rights c.base t (dropLengthEvents c) u ∧ At c s u (c.base+1043) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1472) (amount c.a.q)) := by
  have image := loaded e h.frame
  have ok210 := (e.reads (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  have get210 : peek t.mem (c.frame+40) = amount c.a.q := by
    rw [readView]
    exact val201
  have ok211 := (e.writes (c.a.connection+1472) (.inr (.field (i:=1472) (by decide))))
  let m211 := poke t.mem (c.a.connection+1472) (amount c.a.q)
  have fr211 : Same c s m211 := Same.writeAt e h.frame (.inr (.field (i:=1472) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m211] at image in4 ok210 get210 ok211
  let path : List (Fin 262) := [210, 211]
  have run : Located c.base t path ∧ trace t path = (dropLengthEvents c) ∧ (∀ o ∈ (dropLengthEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropLengthEvents,m211,
      h.ipAt,h.stack,h.live,image,in4,ok210,get210,ok211]
  let u := roll t path
  have raw : u.mem = m211 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropLengthEvents,m211,
      h.ipAt,h.stack,h.live,image,in4,ok210,get210,ok211]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1472) (amount c.a.q)) := by
    rw [raw]
    simp only [m211,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1472) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1472) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr211,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropLengthEvents,m211,
      h.ipAt,h.stack,h.live,image,in4,ok210,get210,ok211]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropLengthEvents,m211,
      h.ipAt,h.stack,h.live,image,in4,ok210,get210,ok211] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropLengthEvents,m211,
      h.ipAt,h.stack,h.live,image,in4,ok210,get210,ok211]


end Libp2p.YamuxFrame.X86_64
