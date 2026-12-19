import Models.OnDisconnectX86_64Events
import Proofs.OnDisconnectX86_64Scratch

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem preparePeer (e : Boundary rights c s)
    (h : At c s t (c.base+24))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input) :
    ∃ u, Segment rights c.base t (preparePeerEvents c) u ∧ At c s u (c.base+29) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.rdx = c.frame+48 := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1
  let path : List (Fin 45) := [5]
  have run : Located c.base t path ∧ trace t path = (preparePeerEvents c) ∧ (∀ o ∈ (preparePeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      preparePeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in1]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      preparePeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in1]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      preparePeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in1]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      preparePeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in1] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      preparePeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in1]


theorem readPeer (e : Boundary rights c s)
    (h : At c s t (c.base+34))
    (val6 : (view t.mem).read64 (c.frame+48) = word (lookup c.a.q)) :
    ∃ u, Segment rights c.base t (readPeerEvents c) u ∧ At c s u (c.base+39) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = word (lookup c.a.q) := by
  have image := loaded e h.frame
  have ok7 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get7 : peek t.mem (c.frame+48) = word (lookup c.a.q) := by
    rw [readView]
    exact val6
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok7 get7
  let path : List (Fin 45) := [7]
  have run : Located c.base t path ∧ trace t path = (readPeerEvents c) ∧ (∀ o ∈ (readPeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readPeerEvents,
      h.ipAt,h.stack,h.live,image,ok7,get7]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readPeerEvents,
      h.ipAt,h.stack,h.live,image,ok7,get7]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readPeerEvents,
      h.ipAt,h.stack,h.live,image,ok7,get7]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readPeerEvents,
      h.ipAt,h.stack,h.live,image,ok7,get7] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readPeerEvents,
      h.ipAt,h.stack,h.live,image,ok7,get7]


theorem getPeer (e : Boundary rights c s)
    (h : At c s t (c.base+49))
    (in4 : t.regs.r8 = word (lookup c.a.q)) :
    ∃ u, Segment rights c.base t (getPeerEvents c) u ∧ At c s u (c.base+57) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = c.a.peer := by
  have addr : word (lookup c.a.q) + c.a.state = c.a.peer := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok10 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get10 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok10 get10
  let path : List (Fin 45) := [10, 11]
  have run : Located c.base t path ∧ trace t path = (getPeerEvents c) ∧ (∀ o ∈ (getPeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,addr,
      h.ipAt,h.stack,h.live,image,in4,ok10,get10]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,addr,
      h.ipAt,h.stack,h.live,image,in4,ok10,get10]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,addr,
      h.ipAt,h.stack,h.live,image,in4,ok10,get10]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,addr,
      h.ipAt,h.stack,h.live,image,in4,ok10,get10] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,addr,
      h.ipAt,h.stack,h.live,image,in4,ok10,get10]


theorem getPrimary (e : Boundary rights c s) (found : lookup c.a.q ≠ 0)
    (h : At c s t (c.base+57))
    (in0 : t.regs.rdi = c.a.state)
    (in4 : t.regs.r8 = c.a.peer)
    (val10 : (view t.mem).read64 (c.a.peer+8) = word c.a.q.primary)
    (val13 : (view t.mem).read64 (c.a.state+1296) = word c.a.q.connections) :
    ∃ u, Segment rights c.base t (getPrimaryEvents c) u ∧ At c s u (c.base+82) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = ((word c.a.q.primary * (1680#64)) + word c.a.q.connections) := by
  have image := loaded e h.frame
  have ok12 := (e.reads (c.a.peer+8) (.inr (.inl (.primary found))))
  have get12 : peek t.mem (c.a.peer+8) = word c.a.q.primary := by
    rw [readView]
    exact val10
  have ok15 := (e.reads (c.a.state+1296) (.inr (.inl .table)))
  have get15 : peek t.mem (c.a.state+1296) = word c.a.q.connections := by
    rw [readView]
    exact val13
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in4 ok12 get12 ok15 get15
  let path : List (Fin 45) := [12, 13, 14, 15, 16]
  have run : Located c.base t path ∧ trace t path = (getPrimaryEvents c) ∧ (∀ o ∈ (getPrimaryEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPrimaryEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok12,get12,ok15,get15]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPrimaryEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok12,get12,ok15,get15]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPrimaryEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok12,get12,ok15,get15]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPrimaryEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok12,get12,ok15,get15] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPrimaryEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok12,get12,ok15,get15]


theorem savePrimary (e : Boundary rights c s)
    (h : At c s t (c.base+82))
    (in4 : t.regs.r8 = x)
    (val17 : (view t.mem).read64 (c.a.input) = c.a.q.handle) :
    ∃ u, Segment rights c.base t (savePrimaryEvents c) u ∧ At c s u (c.base+95) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+72) (x)) ∧
      u.regs.r9 = c.a.q.handle := by
  have image := loaded e h.frame
  have ok17 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m17 := poke t.mem (c.frame+72) (x)
  have fr17 : Same c s m17 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image17 := loaded e fr17
  have ok18 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get18 : peek m17 (c.frame+56) = c.a.input := by
    rw [readView]
    simp only [m17,writeView]
    rw [savedWord e _ (c.frame+72) (c.frame+56) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨56,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.input
  have ok19 := (e.reads (c.a.input) (.inr (.inl .handle)))
  have get19 : peek m17 (c.a.input) = c.a.q.handle := by
    rw [readView]
    simp only [m17,writeView]
    rw [Unchanged.whole (p:=c.a.input) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry .handle hy)))]
    exact val17
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m17] at image in4 ok17 image17 ok18 get18 ok19 get19
  let path : List (Fin 45) := [17, 18, 19]
  have run : Located c.base t path ∧ trace t path = (savePrimaryEvents c) ∧ (∀ o ∈ (savePrimaryEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      savePrimaryEvents,m17,
      h.ipAt,h.stack,h.live,image,in4,ok17,image17,ok18,get18,ok19,get19]
  let u := roll t path
  have raw : u.mem = m17 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      savePrimaryEvents,m17,
      h.ipAt,h.stack,h.live,image,in4,ok17,image17,ok18,get18,ok19,get19]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+72) (x)) := by
    rw [raw]
    simp only [m17,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (x))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr17,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      savePrimaryEvents,m17,
      h.ipAt,h.stack,h.live,image,in4,ok17,image17,ok18,get18,ok19,get19]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      savePrimaryEvents,m17,
      h.ipAt,h.stack,h.live,image,in4,ok17,image17,ok18,get18,ok19,get19] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      savePrimaryEvents,m17,
      h.ipAt,h.stack,h.live,image,in4,ok17,image17,ok18,get18,ok19,get19]


theorem setKey (e : Boundary rights c s)
    (h : At c s t (c.base+95))
    (in5 : t.regs.r9 = x) :
    ∃ u, Segment rights c.base t (setKeyEvents c) u ∧ At c s u (c.base+120) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+64) (((x <<< 32) >>> 32))).write64 (c.frame+40) ((7#64))) := by
  have image := loaded e h.frame
  have ok22 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m22 := poke t.mem (c.frame+64) (((x <<< 32) >>> 32))
  have fr22 : Same c s m22 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image22 := loaded e fr22
  have ok24 := (e.writes (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  let m24 := poke m22 (c.frame+40) ((7#64))
  have fr24 : Same c s m24 := Same.writeAt e fr22 (.inl ⟨40,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m22,m24] at image in5 ok22 image22 ok24
  let path : List (Fin 45) := [20, 21, 22, 23, 24]
  have run : Located c.base t path ∧ trace t path = (setKeyEvents c) ∧ (∀ o ∈ (setKeyEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setKeyEvents,m22,m24,
      h.ipAt,h.stack,h.live,image,in5,ok22,image22,ok24]
  let u := roll t path
  have raw : u.mem = m24 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setKeyEvents,m22,m24,
      h.ipAt,h.stack,h.live,image,in5,ok22,image22,ok24]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+64) (((x <<< 32) >>> 32))).write64 (c.frame+40) ((7#64))) := by
    rw [raw]
    simp only [m22,m24,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (((x <<< 32) >>> 32))) 40 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr24,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setKeyEvents,m22,m24,
      h.ipAt,h.stack,h.live,image,in5,ok22,image22,ok24]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setKeyEvents,m22,m24,
      h.ipAt,h.stack,h.live,image,in5,ok22,image22,ok24] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setKeyEvents,m22,m24,
      h.ipAt,h.stack,h.live,image,in5,ok22,image22,ok24]


theorem findArgs (e : Boundary rights c s)
    (h : At c s t (c.base+120)) :
    ∃ u, Segment rights c.base t (findArgsEvents c) u ∧ At c s u (c.base+135) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+64 ∧
      u.regs.rdx = c.frame+80 := by
  have image := loaded e h.frame
  have ok25 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get25 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok25 get25
  let path : List (Fin 45) := [25, 26, 27]
  have run : Located c.base t path ∧ trace t path = (findArgsEvents c) ∧ (∀ o ∈ (findArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,
      h.ipAt,h.stack,h.live,image,ok25,get25]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,
      h.ipAt,h.stack,h.live,image,ok25,get25]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,
      h.ipAt,h.stack,h.live,image,ok25,get25]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,
      h.ipAt,h.stack,h.live,image,ok25,get25] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,
      h.ipAt,h.stack,h.live,image,ok25,get25]


theorem readOther (e : Boundary rights c s)
    (h : At c s t (c.base+140))
    (val28 : (view t.mem).read64 (c.frame+80) = x) :
    ∃ u, Segment rights c.base t (readOtherEvents c) u ∧ At c s u (c.base+145) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok29 := (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get29 : peek t.mem (c.frame+80) = x := by
    rw [readView]
    exact val28
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok29 get29
  let path : List (Fin 45) := [29]
  have run : Located c.base t path ∧ trace t path = (readOtherEvents c) ∧ (∀ o ∈ (readOtherEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readOtherEvents,
      h.ipAt,h.stack,h.live,image,ok29,get29]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readOtherEvents,
      h.ipAt,h.stack,h.live,image,ok29,get29]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readOtherEvents,
      h.ipAt,h.stack,h.live,image,ok29,get29]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readOtherEvents,
      h.ipAt,h.stack,h.live,image,ok29,get29] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readOtherEvents,
      h.ipAt,h.stack,h.live,image,ok29,get29]


theorem useFirst (e : Boundary rights c s)
    (h : At c s t (c.base+151))
    (val30 : (view t.mem).read64 (c.frame+72) = x) :
    ∃ u, Segment rights c.base t (useFirstEvents c) u ∧ At c s u (c.base+156) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok32 := (e.reads (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  have get32 : peek t.mem (c.frame+72) = x := by
    rw [readView]
    exact val30
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok32 get32
  let path : List (Fin 45) := [32]
  have run : Located c.base t path ∧ trace t path = (useFirstEvents c) ∧ (∀ o ∈ (useFirstEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      useFirstEvents,
      h.ipAt,h.stack,h.live,image,ok32,get32]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      useFirstEvents,
      h.ipAt,h.stack,h.live,image,ok32,get32]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      useFirstEvents,
      h.ipAt,h.stack,h.live,image,ok32,get32]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      useFirstEvents,
      h.ipAt,h.stack,h.live,image,ok32,get32] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      useFirstEvents,
      h.ipAt,h.stack,h.live,image,ok32,get32]


theorem closeArgs (e : Boundary rights c s)
    (h : At c s t (c.base+156))
    (in4 : t.regs.r8 = x) :
    ∃ u, Segment rights c.base t (closeArgsEvents c) u ∧ At c s u (c.base+181) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+48) (x)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+40 ∧
      u.regs.rdx = c.a.actions ∧
      u.regs.rcx = c.a.now := by
  have image := loaded e h.frame
  have ok33 := (e.writes (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  let m33 := poke t.mem (c.frame+48) (x)
  have fr33 : Same c s m33 := Same.writeAt e h.frame (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have image33 := loaded e fr33
  have ok34 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get34 : peek m33 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m33,writeView]
    rw [savedWord e _ (c.frame+48) (c.frame+16) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.state
  have ok36 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get36 : peek m33 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m33,writeView]
    rw [savedWord e _ (c.frame+48) (c.frame+24) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.actions
  have ok37 := (e.reads (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have get37 : peek m33 (c.frame+32) = c.a.now := by
    rw [readView]
    simp only [m33,writeView]
    rw [savedWord e _ (c.frame+48) (c.frame+32) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.time
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m33] at image in4 ok33 image33 ok34 get34 ok36 get36 ok37 get37
  let path : List (Fin 45) := [33, 34, 35, 36, 37]
  have run : Located c.base t path ∧ trace t path = (closeArgsEvents c) ∧ (∀ o ∈ (closeArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      closeArgsEvents,m33,
      h.ipAt,h.stack,h.live,image,in4,ok33,image33,ok34,get34,ok36,get36,ok37,get37]
  let u := roll t path
  have raw : u.mem = m33 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      closeArgsEvents,m33,
      h.ipAt,h.stack,h.live,image,in4,ok33,image33,ok34,get34,ok36,get36,ok37,get37]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+48) (x)) := by
    rw [raw]
    simp only [m33,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (x))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr33,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      closeArgsEvents,m33,
      h.ipAt,h.stack,h.live,image,in4,ok33,image33,ok34,get34,ok36,get36,ok37,get37]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      closeArgsEvents,m33,
      h.ipAt,h.stack,h.live,image,in4,ok33,image33,ok34,get34,ok36,get36,ok37,get37] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      closeArgsEvents,m33,
      h.ipAt,h.stack,h.live,image,in4,ok33,image33,ok34,get34,ok36,get36,ok37,get37]


theorem readAgain (e : Boundary rights c s)
    (h : At c s t (c.base+186))
    (val38 : (view t.mem).read64 (c.frame+80) = x) :
    ∃ u, Segment rights c.base t (readAgainEvents c) u ∧ At c s u (c.base+191) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok39 := (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get39 : peek t.mem (c.frame+80) = x := by
    rw [readView]
    exact val38
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok39 get39
  let path : List (Fin 45) := [39]
  have run : Located c.base t path ∧ trace t path = (readAgainEvents c) ∧ (∀ o ∈ (readAgainEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readAgainEvents,
      h.ipAt,h.stack,h.live,image,ok39,get39]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readAgainEvents,
      h.ipAt,h.stack,h.live,image,ok39,get39]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readAgainEvents,
      h.ipAt,h.stack,h.live,image,ok39,get39]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readAgainEvents,
      h.ipAt,h.stack,h.live,image,ok39,get39] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readAgainEvents,
      h.ipAt,h.stack,h.live,image,ok39,get39]


end Libp2p.OnDisconnect.X86_64
