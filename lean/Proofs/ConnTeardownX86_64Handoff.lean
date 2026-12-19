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

theorem commitIndex (e : Boundary rights c s) (bound : c.a.q.peer ≠ -1)
    (h : At c s t (c.base+646))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = word (alternate c.a.q))
    (in4 : t.regs.r8 = c.a.peer)
    (in6 : t.regs.r10 = word (newIndex c.a.q)) :
    ∃ u, Segment rights c.base t (commitIndexEvents c) u ∧ At c s u (c.base+653) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.peer+8) (word (newIndex c.a.q))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = (word (alternate c.a.q) + c.a.state) ∧
      u.regs.r8 = c.a.peer := by
  have image := loaded e h.frame
  have ok125 := (e.writes (c.a.peer+8) (.inr (.peerField bound 8 (by decide) (by decide))))
  let m125 := poke t.mem (c.a.peer+8) (word (newIndex c.a.q))
  have fr125 : Same c s m125 := Same.writeAt e h.frame (.inr (.peerField bound 8 (by decide) (by decide))) _
  have image125 := loaded e fr125
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m125] at image in0 in3 in4 in6 ok125 image125
  let path : List (Fin 213) := [125, 126]
  have run : Located c.base t path ∧ trace t path = (commitIndexEvents c) ∧ (∀ o ∈ (commitIndexEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      commitIndexEvents,m125,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok125,image125]
  let u := roll t path
  have raw : u.mem = m125 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      commitIndexEvents,m125,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok125,image125]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.peer+8) (word (newIndex c.a.q))) := by
    rw [raw]
    simp only [m125,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.peerField bound 8 (by decide) (by decide)) (word (newIndex c.a.q)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr125,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      commitIndexEvents,m125,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok125,image125]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      commitIndexEvents,m125,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok125,image125] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      commitIndexEvents,m125,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok125,image125]

theorem directionBits (e : Boundary rights c s) (bound : c.a.q.peer ≠ -1) (hit : alternate c.a.q ≠ 0)
    (h : At c s t (c.base+653))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.other)
    (in4 : t.regs.r8 = c.a.peer)
    (val124 : (view t.mem).read64 (c.a.other+8) = c.a.q.replacement.flags)
    (val126 : (view t.mem).read64 (c.a.peer+72) = c.a.q.peerFlags) :
    ∃ u, Segment rights c.base t (directionBitsEvents c) u ∧ At c s u (c.base+672) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.other ∧
      u.regs.r8 = c.a.peer ∧
      u.regs.r10 = ((c.a.q.peerFlags &&& (-2)) ||| (c.a.q.replacement.flags &&& 1)) := by
  have image := loaded e h.frame
  have ok127 := (e.reads (c.a.other+8) (.inr (.inl (.alternateField hit 8 (by decide) (by decide)))))
  have get127 : peek t.mem (c.a.other+8) = c.a.q.replacement.flags := by
    rw [readView]
    exact val124
  have ok129 := (e.reads (c.a.peer+72) (.inr (.inl (.peerField bound 72 (by decide) (by decide)))))
  have get129 : peek t.mem (c.a.peer+72) = c.a.q.peerFlags := by
    rw [readView]
    exact val126
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 in4 ok127 get127 ok129 get129
  let path : List (Fin 213) := [127, 128, 129, 130, 131]
  have run : Located c.base t path ∧ trace t path = (directionBitsEvents c) ∧ (∀ o ∈ (directionBitsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      directionBitsEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok127,get127,ok129,get129]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      directionBitsEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok127,get127,ok129,get129]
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
      directionBitsEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok127,get127,ok129,get129]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      directionBitsEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok127,get127,ok129,get129] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      directionBitsEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok127,get127,ok129,get129]

theorem commitFlags (e : Boundary rights c s) (bound : c.a.q.peer ≠ -1)
    (h : At c s t (c.base+672))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.other)
    (in4 : t.regs.r8 = c.a.peer)
    (in6 : t.regs.r10 = direction c.a.q) :
    ∃ u, Segment rights c.base t (commitFlagsEvents c) u ∧ At c s u (c.base+676) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.peer+72) (direction c.a.q)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.other ∧
      u.regs.r8 = c.a.peer := by
  have image := loaded e h.frame
  have ok132 := (e.writes (c.a.peer+72) (.inr (.peerField bound 72 (by decide) (by decide))))
  let m132 := poke t.mem (c.a.peer+72) (direction c.a.q)
  have fr132 : Same c s m132 := Same.writeAt e h.frame (.inr (.peerField bound 72 (by decide) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m132] at image in0 in3 in4 in6 ok132
  let path : List (Fin 213) := [132]
  have run : Located c.base t path ∧ trace t path = (commitFlagsEvents c) ∧ (∀ o ∈ (commitFlagsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      commitFlagsEvents,m132,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok132]
  let u := roll t path
  have raw : u.mem = m132 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      commitFlagsEvents,m132,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok132]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.peer+72) (direction c.a.q)) := by
    rw [raw]
    simp only [m132,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.peerField bound 72 (by decide) (by decide)) (direction c.a.q))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr132,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      commitFlagsEvents,m132,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok132]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      commitFlagsEvents,m132,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok132] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      commitFlagsEvents,m132,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in6,ok132]

theorem addressLo (e : Boundary rights c s) (bound : c.a.q.peer ≠ -1) (hit : alternate c.a.q ≠ 0)
    (h : At c s t (c.base+676))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.other)
    (in4 : t.regs.r8 = c.a.peer)
    (val130 : (view t.mem).read64 (c.a.other+48) = c.a.q.replacement.ipLow) :
    ∃ u, Segment rights c.base t (addressLoEvents c) u ∧ At c s u (c.base+684) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.peer+96) (c.a.q.replacement.ipLow)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.other ∧
      u.regs.r8 = c.a.peer := by
  have image := loaded e h.frame
  have ok133 := (e.reads (c.a.other+48) (.inr (.inl (.alternateField hit 48 (by decide) (by decide)))))
  have get133 : peek t.mem (c.a.other+48) = c.a.q.replacement.ipLow := by
    rw [readView]
    exact val130
  have ok134 := (e.writes (c.a.peer+96) (.inr (.peerField bound 96 (by decide) (by decide))))
  let m134 := poke t.mem (c.a.peer+96) (c.a.q.replacement.ipLow)
  have fr134 : Same c s m134 := Same.writeAt e h.frame (.inr (.peerField bound 96 (by decide) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m134] at image in0 in3 in4 ok133 get133 ok134
  let path : List (Fin 213) := [133, 134]
  have run : Located c.base t path ∧ trace t path = (addressLoEvents c) ∧ (∀ o ∈ (addressLoEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressLoEvents,m134,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok133,get133,ok134]
  let u := roll t path
  have raw : u.mem = m134 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressLoEvents,m134,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok133,get133,ok134]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.peer+96) (c.a.q.replacement.ipLow)) := by
    rw [raw]
    simp only [m134,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.peerField bound 96 (by decide) (by decide)) (c.a.q.replacement.ipLow))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr134,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressLoEvents,m134,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok133,get133,ok134]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressLoEvents,m134,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok133,get133,ok134] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressLoEvents,m134,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok133,get133,ok134]

theorem addressHi (e : Boundary rights c s) (bound : c.a.q.peer ≠ -1) (hit : alternate c.a.q ≠ 0)
    (h : At c s t (c.base+684))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.other)
    (in4 : t.regs.r8 = c.a.peer)
    (val132 : (view t.mem).read64 (c.a.other+56) = c.a.q.replacement.ipHigh) :
    ∃ u, Segment rights c.base t (addressHiEvents c) u ∧ At c s u (c.base+692) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.peer+104) (c.a.q.replacement.ipHigh)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.other ∧
      u.regs.r8 = c.a.peer := by
  have image := loaded e h.frame
  have ok135 := (e.reads (c.a.other+56) (.inr (.inl (.alternateField hit 56 (by decide) (by decide)))))
  have get135 : peek t.mem (c.a.other+56) = c.a.q.replacement.ipHigh := by
    rw [readView]
    exact val132
  have ok136 := (e.writes (c.a.peer+104) (.inr (.peerField bound 104 (by decide) (by decide))))
  let m136 := poke t.mem (c.a.peer+104) (c.a.q.replacement.ipHigh)
  have fr136 : Same c s m136 := Same.writeAt e h.frame (.inr (.peerField bound 104 (by decide) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m136] at image in0 in3 in4 ok135 get135 ok136
  let path : List (Fin 213) := [135, 136]
  have run : Located c.base t path ∧ trace t path = (addressHiEvents c) ∧ (∀ o ∈ (addressHiEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressHiEvents,m136,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok135,get135,ok136]
  let u := roll t path
  have raw : u.mem = m136 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressHiEvents,m136,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok135,get135,ok136]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.peer+104) (c.a.q.replacement.ipHigh)) := by
    rw [raw]
    simp only [m136,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.peerField bound 104 (by decide) (by decide)) (c.a.q.replacement.ipHigh))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr136,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressHiEvents,m136,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok135,get135,ok136]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressHiEvents,m136,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok135,get135,ok136] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressHiEvents,m136,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok135,get135,ok136]

theorem addressFamily (e : Boundary rights c s) (bound : c.a.q.peer ≠ -1) (hit : alternate c.a.q ≠ 0)
    (h : At c s t (c.base+692))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.other)
    (in4 : t.regs.r8 = c.a.peer)
    (val134 : (view t.mem).read64 (c.a.other+32) = c.a.q.replacement.family) :
    ∃ u, Segment rights c.base t (addressFamilyEvents c) u ∧ At c s u (c.base+700) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.peer+112) (c.a.q.replacement.family)) ∧
      u.regs.rdi = c.a.state := by
  have image := loaded e h.frame
  have ok137 := (e.reads (c.a.other+32) (.inr (.inl (.alternateField hit 32 (by decide) (by decide)))))
  have get137 : peek t.mem (c.a.other+32) = c.a.q.replacement.family := by
    rw [readView]
    exact val134
  have ok138 := (e.writes (c.a.peer+112) (.inr (.peerField bound 112 (by decide) (by decide))))
  let m138 := poke t.mem (c.a.peer+112) (c.a.q.replacement.family)
  have fr138 : Same c s m138 := Same.writeAt e h.frame (.inr (.peerField bound 112 (by decide) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m138] at image in0 in3 in4 ok137 get137 ok138
  let path : List (Fin 213) := [137, 138]
  have run : Located c.base t path ∧ trace t path = (addressFamilyEvents c) ∧ (∀ o ∈ (addressFamilyEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressFamilyEvents,m138,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok137,get137,ok138]
  let u := roll t path
  have raw : u.mem = m138 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressFamilyEvents,m138,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok137,get137,ok138]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.peer+112) (c.a.q.replacement.family)) := by
    rw [raw]
    simp only [m138,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.peerField bound 112 (by decide) (by decide)) (c.a.q.replacement.family))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr138,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressFamilyEvents,m138,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok137,get137,ok138]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressFamilyEvents,m138,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok137,get137,ok138] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addressFamilyEvents,m138,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok137,get137,ok138]

theorem restartArgs (e : Boundary rights c s)
    (h : At c s t (c.base+700))
    (in0 : t.regs.rdi = c.a.state) :
    ∃ u, Segment rights c.base t (restartArgsEvents c) u ∧ At c s u (c.base+705) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+64 := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0
  let path : List (Fin 213) := [139]
  have run : Located c.base t path ∧ trace t path = (restartArgsEvents c) ∧ (∀ o ∈ (restartArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      restartArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      restartArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      restartArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      restartArgsEvents,
      h.ipAt,h.stack,h.live,image,in0] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      restartArgsEvents,
      h.ipAt,h.stack,h.live,image,in0]


end Libp2p.ConnTeardown.X86_64
