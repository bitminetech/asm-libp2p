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


theorem getMatch (e : Boundary rights c s)
    (h : At c s t (c.base+373))
    (val76 : (view t.mem).read64 (c.frame+88) = lookup c.a.q) :
    ∃ u, Segment rights c.base t (getMatchEvents c) u ∧ At c s u (c.base+378) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r9 = lookup c.a.q := by
  have image := loaded e h.frame
  have ok81 := (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get81 : peek t.mem (c.frame+88) = lookup c.a.q := by
    rw [readView]
    exact val76
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok81 get81
  let path : List (Fin 262) := [81]
  have run : Located c.base t path ∧ trace t path = (getMatchEvents c) ∧ (∀ o ∈ (getMatchEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getMatchEvents,
      h.ipAt,h.stack,h.live,image,ok81,get81]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getMatchEvents,
      h.ipAt,h.stack,h.live,image,ok81,get81]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getMatchEvents,
      h.ipAt,h.stack,h.live,image,ok81,get81]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getMatchEvents,
      h.ipAt,h.stack,h.live,image,ok81,get81] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getMatchEvents,
      h.ipAt,h.stack,h.live,image,ok81,get81]


theorem setFlags (e : Boundary rights c s)
    (h : At c s t (c.base+388))
    (in5 : t.regs.r9 = lookup c.a.q)
    (val79 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q))
    (val81 : (view t.mem).read64 (c.frame+112) = flags c.a.q) :
    ∃ u, Segment rights c.base t (setFlagsEvents c) u ∧ At c s u (c.base+413) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1480) (flags c.a.q)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = lookup c.a.q := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok84 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get84 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok85 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get85 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val79
  have ok87 := (e.reads (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  have get87 : peek t.mem (c.frame+112) = flags c.a.q := by
    rw [readView]
    exact val81
  have ok88 := (e.writes (c.a.connection+1480) (.inr (.field (i:=1480) (by decide))))
  let m88 := poke t.mem (c.a.connection+1480) (flags c.a.q)
  have fr88 : Same c s m88 := Same.writeAt e h.frame (.inr (.field (i:=1480) (by decide))) _
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m88] at image in5 ok84 get84 ok85 get85 ok87 get87 ok88
  let path : List (Fin 262) := [84, 85, 86, 87, 88]
  have run : Located c.base t path ∧ trace t path = (setFlagsEvents c) ∧ (∀ o ∈ (setFlagsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setFlagsEvents,m88,addr,
      h.ipAt,h.stack,h.live,image,in5,ok84,get84,ok85,get85,ok87,get87,ok88]
  let u := roll t path
  have raw : u.mem = m88 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setFlagsEvents,m88,addr,
      h.ipAt,h.stack,h.live,image,in5,ok84,get84,ok85,get85,ok87,get87,ok88]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1480) (flags c.a.q)) := by
    rw [raw]
    simp only [m88,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1480) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1480) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr88,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setFlagsEvents,m88,addr,
      h.ipAt,h.stack,h.live,image,in5,ok84,get84,ok85,get85,ok87,get87,ok88]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setFlagsEvents,m88,addr,
      h.ipAt,h.stack,h.live,image,in5,ok84,get84,ok85,get85,ok87,get87,ok88] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setFlagsEvents,m88,addr,
      h.ipAt,h.stack,h.live,image,in5,ok84,get84,ok85,get85,ok87,get87,ok88]


theorem indexArgs (e : Boundary rights c s)
    (h : At c s t (c.base+423))
    (in0 : t.regs.rdi = c.a.state) :
    ∃ u, Segment rights c.base t (indexArgsEvents c) u ∧ At c s u (c.base+433) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+88 ∧
      u.regs.rdx = c.frame+96 := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0
  let path : List (Fin 262) := [91, 92]
  have run : Located c.base t path ∧ trace t path = (indexArgsEvents c) ∧ (∀ o ∈ (indexArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      indexArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      indexArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]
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
      indexArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      indexArgsEvents,
      h.ipAt,h.stack,h.live,image,in0] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      indexArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]


theorem setIndex (e : Boundary rights c s)
    (h : At c s t (c.base+438))
    (val88 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q))
    (val90 : (view t.mem).read64 (c.frame+96) = index c.a.q) :
    ∃ u, Segment rights c.base t (setIndexEvents c) u ∧ At c s u (c.base+463) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1464) (index c.a.q)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = index c.a.q ∧
      u.regs.r8 = c.a.connection := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok94 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get94 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok95 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get95 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val88
  have ok97 := (e.reads (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  have get97 : peek t.mem (c.frame+96) = index c.a.q := by
    rw [readView]
    exact val90
  have ok98 := (e.writes (c.a.connection+1464) (.inr (.field (i:=1464) (by decide))))
  let m98 := poke t.mem (c.a.connection+1464) (index c.a.q)
  have fr98 : Same c s m98 := Same.writeAt e h.frame (.inr (.field (i:=1464) (by decide))) _
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m98] at image ok94 get94 ok95 get95 ok97 get97 ok98
  let path : List (Fin 262) := [94, 95, 96, 97, 98]
  have run : Located c.base t path ∧ trace t path = (setIndexEvents c) ∧ (∀ o ∈ (setIndexEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setIndexEvents,m98,addr,
      h.ipAt,h.stack,h.live,image,ok94,get94,ok95,get95,ok97,get97,ok98]
  let u := roll t path
  have raw : u.mem = m98 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setIndexEvents,m98,addr,
      h.ipAt,h.stack,h.live,image,ok94,get94,ok95,get95,ok97,get97,ok98]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1464) (index c.a.q)) := by
    rw [raw]
    simp only [m98,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1464) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1464) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr98,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setIndexEvents,m98,addr,
      h.ipAt,h.stack,h.live,image,ok94,get94,ok95,get95,ok97,get97,ok98]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setIndexEvents,m98,addr,
      h.ipAt,h.stack,h.live,image,ok94,get94,ok95,get95,ok97,get97,ok98] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setIndexEvents,m98,addr,
      h.ipAt,h.stack,h.live,image,ok94,get94,ok95,get95,ok97,get97,ok98]


theorem getSlot (e : Boundary rights c s)
    (h : At c s t (c.base+463))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (in4 : t.regs.r8 = c.a.connection)
    (val92 : (view t.mem).read64 (c.frame+88) = lookup c.a.q)
    (val94 : (view t.mem).read64 (c.frame+40) = amount c.a.q)
    (val95 : (view t.mem).read64 (c.frame+104) = kind c.a.q) :
    ∃ u, Segment rights c.base t (getSlotEvents c) u ∧ At c s u (c.base+481) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = c.a.row ∧
      u.regs.r10 = amount c.a.q ∧
      u.regs.r11 = kind c.a.q := by
  have addr : lookup c.a.q + c.a.state = c.a.row := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok99 := (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get99 : peek t.mem (c.frame+88) = lookup c.a.q := by
    rw [readView]
    exact val92
  have ok101 := (e.reads (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  have get101 : peek t.mem (c.frame+40) = amount c.a.q := by
    rw [readView]
    exact val94
  have ok102 := (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get102 : peek t.mem (c.frame+104) = kind c.a.q := by
    rw [readView]
    exact val95
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 in4 ok99 get99 ok101 get101 ok102 get102
  let path : List (Fin 262) := [99, 100, 101, 102]
  have run : Located c.base t path ∧ trace t path = (getSlotEvents c) ∧ (∀ o ∈ (getSlotEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok99,get99,ok101,get101,ok102,get102]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok99,get99,ok101,get101,ok102,get102]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok99,get99,ok101,get101,ok102,get102]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok99,get99,ok101,get101,ok102,get102] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,addr,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok99,get99,ok101,get101,ok102,get102]


end Libp2p.YamuxFrame.X86_64
