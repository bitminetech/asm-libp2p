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

theorem peerValue (e : Boundary rights c s)
    (h : At c s t (c.base+472))
    (in0 : t.regs.rdi = c.a.state)
    (in4 : t.regs.r8 = c.a.connection)
    (val88 : (view t.mem).read64 (c.a.connection+16) = c.a.q.peer) :
    ∃ u, Segment rights c.base t (peerValueEvents c) u ∧ At c s u (c.base+476) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.q.peer ∧
      u.regs.r8 = c.a.connection := by
  have image := loaded e h.frame
  have ok89 := (e.reads (c.a.connection+16) (.inr (.inl (.connField 16 (by decide) (by decide)))))
  have get89 : peek t.mem (c.a.connection+16) = c.a.q.peer := by
    rw [readView]
    exact val88
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in4 ok89 get89
  let path : List (Fin 213) := [89]
  have run : Located c.base t path ∧ trace t path = (peerValueEvents c) ∧ (∀ o ∈ (peerValueEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerValueEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok89,get89]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerValueEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok89,get89]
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
      peerValueEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok89,get89]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerValueEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok89,get89] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerValueEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok89,get89]

theorem detach (e : Boundary rights c s)
    (h : At c s t (c.base+486))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.q.peer)
    (in4 : t.regs.r8 = c.a.connection) :
    ∃ u, Segment rights c.base t (detachEvents c) u ∧ At c s u (c.base+497) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+16) ((-1#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.q.peer := by
  have image := loaded e h.frame
  have ok93 := (e.writes (c.a.connection+16) (.inr (.connField 16 (by decide) (by decide))))
  let m93 := poke t.mem (c.a.connection+16) ((-1#64))
  have fr93 : Same c s m93 := Same.writeAt e h.frame (.inr (.connField 16 (by decide) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m93] at image in0 in3 in4 ok93
  let path : List (Fin 213) := [92, 93]
  have run : Located c.base t path ∧ trace t path = (detachEvents c) ∧ (∀ o ∈ (detachEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      detachEvents,m93,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok93]
  let u := roll t path
  have raw : u.mem = m93 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      detachEvents,m93,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok93]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+16) ((-1#64))) := by
    rw [raw]
    simp only [m93,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.connField 16 (by decide) (by decide)) ((-1#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr93,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      detachEvents,m93,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok93]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      detachEvents,m93,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok93] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      detachEvents,m93,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok93]

theorem query (e : Boundary rights c s)
    (h : At c s t (c.base+497))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.q.peer) :
    ∃ u, Segment rights c.base t (queryEvents c) u ∧ At c s u (c.base+512) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+64) (c.a.q.peer)).write64 (c.frame+72) (word (conn c.a.q))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.q.peer ∧
      u.regs.r10 = word (conn c.a.q) := by
  have image := loaded e h.frame
  have ok94 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m94 := poke t.mem (c.frame+64) (c.a.q.peer)
  have fr94 : Same c s m94 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image94 := loaded e fr94
  have ok95 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get95 : peek m94 (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    simp only [m94,writeView]
    rw [savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.offset
  have ok96 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m96 := poke m94 (c.frame+72) (word (conn c.a.q))
  have fr96 : Same c s m96 := Same.writeAt e fr94 (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m94,m96] at image in0 in3 ok94 image94 ok95 get95 ok96
  let path : List (Fin 213) := [94, 95, 96]
  have run : Located c.base t path ∧ trace t path = (queryEvents c) ∧ (∀ o ∈ (queryEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      queryEvents,m94,m96,
      h.ipAt,h.stack,h.live,image,in0,in3,ok94,image94,ok95,get95,ok96]
  let u := roll t path
  have raw : u.mem = m96 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      queryEvents,m94,m96,
      h.ipAt,h.stack,h.live,image,in0,in3,ok94,image94,ok95,get95,ok96]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+64) (c.a.q.peer)).write64 (c.frame+72) (word (conn c.a.q))) := by
    rw [raw]
    simp only [m94,m96,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (c.a.q.peer)) 72 (by decide) (by decide) (by decide) (word (conn c.a.q)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr96,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      queryEvents,m94,m96,
      h.ipAt,h.stack,h.live,image,in0,in3,ok94,image94,ok95,get95,ok96]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      queryEvents,m94,m96,
      h.ipAt,h.stack,h.live,image,in0,in3,ok94,image94,ok95,get95,ok96] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      queryEvents,m94,m96,
      h.ipAt,h.stack,h.live,image,in0,in3,ok94,image94,ok95,get95,ok96]

theorem seekArgs (e : Boundary rights c s)
    (h : At c s t (c.base+575))
    (in0 : t.regs.rdi = c.a.state) :
    ∃ u, Segment rights c.base t (seekArgsEvents c) u ∧ At c s u (c.base+585) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+64 ∧
      u.regs.rdx = c.frame+80 := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0
  let path : List (Fin 213) := [110, 111]
  have run : Located c.base t path ∧ trace t path = (seekArgsEvents c) ∧ (∀ o ∈ (seekArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      seekArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      seekArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]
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
      seekArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      seekArgsEvents,
      h.ipAt,h.stack,h.live,image,in0] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      seekArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]

theorem answer (e : Boundary rights c s)
    (h : At c s t (c.base+590))
    (val110 : (view t.mem).read64 (c.frame+80) = word (alternate c.a.q)) :
    ∃ u, Segment rights c.base t (answerEvents c) u ∧ At c s u (c.base+595) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rcx = word (alternate c.a.q) := by
  have image := loaded e h.frame
  have ok113 := (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get113 : peek t.mem (c.frame+80) = word (alternate c.a.q) := by
    rw [readView]
    exact val110
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok113 get113
  let path : List (Fin 213) := [113]
  have run : Located c.base t path ∧ trace t path = (answerEvents c) ∧ (∀ o ∈ (answerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      answerEvents,
      h.ipAt,h.stack,h.live,image,ok113,get113]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      answerEvents,
      h.ipAt,h.stack,h.live,image,ok113,get113]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      answerEvents,
      h.ipAt,h.stack,h.live,image,ok113,get113]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      answerEvents,
      h.ipAt,h.stack,h.live,image,ok113,get113] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      answerEvents,
      h.ipAt,h.stack,h.live,image,ok113,get113]


end Libp2p.ConnTeardown.X86_64
