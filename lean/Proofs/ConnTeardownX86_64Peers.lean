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

theorem peerOffsetOf (e : Boundary rights c s) {r : StreamKill.Request}
    (h : At c s t (c.base+387))
    (in0 : t.regs.rdi = c.a.state)
    (in6 : t.regs.r10 = r.free.peer)
    (val72 : (view t.mem).read64 (c.a.state+1328) = word c.a.q.peers) :
    ∃ u, Segment rights c.base t (peerOffsetOfEvents c) u ∧ At c s u (c.base+408) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r10 = ((r.free.peer * (184#64)) + word c.a.q.peers) := by
  have image := loaded e h.frame
  have ok75 := (e.reads (c.a.state+1328) (.inr (.inl (.config 1328 (by decide) (by decide)))))
  have get75 : peek t.mem (c.a.state+1328) = word c.a.q.peers := by
    rw [readView]
    exact val72
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in6 ok75 get75
  let path : List (Fin 213) := [73, 74, 75, 76]
  have run : Located c.base t path ∧ trace t path = (peerOffsetOfEvents c) ∧ (∀ o ∈ (peerOffsetOfEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerOffsetOfEvents,
      h.ipAt,h.stack,h.live,image,in0,in6,ok75,get75]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerOffsetOfEvents,
      h.ipAt,h.stack,h.live,image,in0,in6,ok75,get75]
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
      peerOffsetOfEvents,
      h.ipAt,h.stack,h.live,image,in0,in6,ok75,get75]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerOffsetOfEvents,
      h.ipAt,h.stack,h.live,image,in0,in6,ok75,get75] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerOffsetOfEvents,
      h.ipAt,h.stack,h.live,image,in0,in6,ok75,get75]

theorem rowPointer (e : Boundary rights c s) {r : StreamKill.Request}
    (h : At c s t (c.base+408))
    (in0 : t.regs.rdi = c.a.state)
    (in6 : t.regs.r10 = word (StreamFree.gossip r.free)) :
    ∃ u, Segment rights c.base t (rowPointerEvents c) u ∧ At c s u (c.base+416) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+120) (word (StreamFree.gossip r.free))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r10 = (word (StreamFree.gossip r.free) + c.a.state) := by
  have image := loaded e h.frame
  have ok77 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m77 := poke t.mem (c.frame+120) (word (StreamFree.gossip r.free))
  have fr77 : Same c s m77 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image77 := loaded e fr77
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m77] at image in0 in6 ok77 image77
  let path : List (Fin 213) := [77, 78]
  have run : Located c.base t path ∧ trace t path = (rowPointerEvents c) ∧ (∀ o ∈ (rowPointerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rowPointerEvents,m77,
      h.ipAt,h.stack,h.live,image,in0,in6,ok77,image77]
  let u := roll t path
  have raw : u.mem = m77 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rowPointerEvents,m77,
      h.ipAt,h.stack,h.live,image,in0,in6,ok77,image77]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+120) (word (StreamFree.gossip r.free))) := by
    rw [raw]
    simp only [m77,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) (word (StreamFree.gossip r.free)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr77,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rowPointerEvents,m77,
      h.ipAt,h.stack,h.live,image,in0,in6,ok77,image77]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rowPointerEvents,m77,
      h.ipAt,h.stack,h.live,image,in0,in6,ok77,image77] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rowPointerEvents,m77,
      h.ipAt,h.stack,h.live,image,in0,in6,ok77,image77]

theorem recordOffset (e : Boundary rights c s)
    (h : At c s t (c.base+512))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.q.peer)
    (in6 : t.regs.r10 = word (conn c.a.q))
    (val97 : (view t.mem).read64 (c.a.state+1328) = word c.a.q.peers) :
    ∃ u, Segment rights c.base t (recordOffsetEvents c) u ∧ At c s u (c.base+533) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = ((c.a.q.peer * (184#64)) + word c.a.q.peers) ∧
      u.regs.r10 = word (conn c.a.q) := by
  have image := loaded e h.frame
  have ok99 := (e.reads (c.a.state+1328) (.inr (.inl (.config 1328 (by decide) (by decide)))))
  have get99 : peek t.mem (c.a.state+1328) = word c.a.q.peers := by
    rw [readView]
    exact val97
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 in6 ok99 get99
  let path : List (Fin 213) := [97, 98, 99, 100]
  have run : Located c.base t path ∧ trace t path = (recordOffsetEvents c) ∧ (∀ o ∈ (recordOffsetEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      recordOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in6,ok99,get99]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      recordOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in6,ok99,get99]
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
      recordOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in6,ok99,get99]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      recordOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in6,ok99,get99] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      recordOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in6,ok99,get99]

theorem peerPointer (e : Boundary rights c s)
    (h : At c s t (c.base+533))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = word (peerOffset c.a.q))
    (in6 : t.regs.r10 = word (conn c.a.q)) :
    ∃ u, Segment rights c.base t (peerPointerEvents c) u ∧ At c s u (c.base+536) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = (word (peerOffset c.a.q) + c.a.state) ∧
      u.regs.r10 = word (conn c.a.q) := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 in6
  let path : List (Fin 213) := [101]
  have run : Located c.base t path ∧ trace t path = (peerPointerEvents c) ∧ (∀ o ∈ (peerPointerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerPointerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in6]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerPointerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in6]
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
      peerPointerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in6]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerPointerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in6] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerPointerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in6]


end Libp2p.ConnTeardown.X86_64
