import Models.ConnTeardownX86_64Events
import Proofs.ConnTeardownX86_64Scratch
import Proofs.ConnTeardownX86_64Facts

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem rememberPeer (e : Boundary rights c s) (bound : c.a.q.peer ≠ -1)
    (h : At c s t (c.base+536))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.peer)
    (in6 : t.regs.r10 = word (conn c.a.q))
    (val101 : (view t.mem).read64 (c.a.peer+8) = c.a.q.primary) :
    ∃ u, Segment rights c.base t (rememberPeerEvents c) u ∧ At c s u (c.base+545) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+56) (c.a.peer)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r9 = c.a.q.primary ∧
      u.regs.r10 = word (conn c.a.q) := by
  have image := loaded e h.frame
  have ok102 := (e.writes (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  let m102 := poke t.mem (c.frame+56) (c.a.peer)
  have fr102 : Same c s m102 := Same.writeAt e h.frame (.inl ⟨56,by decide,by decide,by decide,rfl⟩) _
  have image102 := loaded e fr102
  have ok103 := (e.reads (c.a.peer+8) (.inr (.inl (.peerField bound 8 (by decide) (by decide)))))
  have get103 : peek m102 (c.a.peer+8) = c.a.q.primary := by
    rw [readView]
    simp only [m102,writeView]
    rw [Unchanged.whole (p:=c.a.peer+8) (keepStore _ _ (p:=c.frame+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨56,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.peerField bound 8 (by decide) (by decide)) hy)))]
    exact val101
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m102] at image in0 in3 in6 ok102 image102 ok103 get103
  let path : List (Fin 213) := [102, 103]
  have run : Located c.base t path ∧ trace t path = (rememberPeerEvents c) ∧ (∀ o ∈ (rememberPeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m102,
      h.ipAt,h.stack,h.live,image,in0,in3,in6,ok102,image102,ok103,get103]
  let u := roll t path
  have raw : u.mem = m102 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m102,
      h.ipAt,h.stack,h.live,image,in0,in3,in6,ok102,image102,ok103,get103]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+56) (c.a.peer)) := by
    rw [raw]
    simp only [m102,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 56 (by decide) (by decide) (by decide) (c.a.peer))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr102,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m102,
      h.ipAt,h.stack,h.live,image,in0,in3,in6,ok102,image102,ok103,get103]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m102,
      h.ipAt,h.stack,h.live,image,in0,in3,in6,ok102,image102,ok103,get103] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m102,
      h.ipAt,h.stack,h.live,image,in0,in3,in6,ok102,image102,ok103,get103]

theorem primaryOffset (e : Boundary rights c s)
    (h : At c s t (c.base+545))
    (in0 : t.regs.rdi = c.a.state)
    (in5 : t.regs.r9 = c.a.q.primary)
    (in6 : t.regs.r10 = word (conn c.a.q))
    (val104 : (view t.mem).read64 (c.a.state+1296) = word c.a.q.connections) :
    ∃ u, Segment rights c.base t (primaryOffsetEvents c) u ∧ At c s u (c.base+566) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r9 = ((c.a.q.primary * (1680#64)) + word c.a.q.connections) ∧
      u.regs.r10 = word (conn c.a.q) := by
  have image := loaded e h.frame
  have ok106 := (e.reads (c.a.state+1296) (.inr (.inl (.config 1296 (by decide) (by decide)))))
  have get106 : peek t.mem (c.a.state+1296) = word c.a.q.connections := by
    rw [readView]
    exact val104
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in5 in6 ok106 get106
  let path : List (Fin 213) := [104, 105, 106, 107]
  have run : Located c.base t path ∧ trace t path = (primaryOffsetEvents c) ∧ (∀ o ∈ (primaryOffsetEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      primaryOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in5,in6,ok106,get106]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      primaryOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in5,in6,ok106,get106]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      primaryOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in5,in6,ok106,get106]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      primaryOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in5,in6,ok106,get106] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      primaryOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in5,in6,ok106,get106]

theorem replacement (e : Boundary rights c s)
    (h : At c s t (c.base+601))
    (in3 : t.regs.rcx = word (alternate c.a.q))
    (val114 : (view t.mem).read64 (c.frame+56) = c.a.peer)
    (val115 : (view t.mem).read64 (c.a.state+1296) = word c.a.q.connections) :
    ∃ u, Segment rights c.base t (replacementEvents c) u ∧ At c s u (c.base+624) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = word (alternate c.a.q) ∧
      u.regs.r8 = c.a.peer ∧
      u.regs.r10 = (word (alternate c.a.q) - word c.a.q.connections) := by
  have image := loaded e h.frame
  have ok116 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get116 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok117 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get117 : peek t.mem (c.frame+56) = c.a.peer := by
    rw [readView]
    exact val114
  have ok118 := (e.reads (c.a.state+1296) (.inr (.inl (.config 1296 (by decide) (by decide)))))
  have get118 : peek t.mem (c.a.state+1296) = word c.a.q.connections := by
    rw [readView]
    exact val115
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in3 ok116 get116 ok117 get117 ok118 get118
  let path : List (Fin 213) := [116, 117, 118, 119, 120]
  have run : Located c.base t path ∧ trace t path = (replacementEvents c) ∧ (∀ o ∈ (replacementEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      replacementEvents,
      h.ipAt,h.stack,h.live,image,in3,ok116,get116,ok117,get117,ok118,get118]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      replacementEvents,
      h.ipAt,h.stack,h.live,image,in3,ok116,get116,ok117,get117,ok118,get118]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      replacementEvents,
      h.ipAt,h.stack,h.live,image,in3,ok116,get116,ok117,get117,ok118,get118]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      replacementEvents,
      h.ipAt,h.stack,h.live,image,in3,ok116,get116,ok117,get117,ok118,get118] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      replacementEvents,
      h.ipAt,h.stack,h.live,image,in3,ok116,get116,ok117,get117,ok118,get118]


end Libp2p.ConnTeardown.X86_64
