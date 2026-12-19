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

theorem tables (e : Boundary rights c s) {r : StreamKill.Request}
    (h : At c s t (c.base+72))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = StreamFree.index r.free)
    (in4 : t.regs.r8 = c.a.connection)
    (val15 : (view t.mem).read64 (c.a.state+1312) = word r.free.streams) :
    ∃ u, Segment rights c.base t (tablesEvents c) u ∧ At c s u (c.base+95) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+88) (StreamFree.index r.free)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = (StreamFree.index r.free * (368#64)) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = word r.free.streams := by
  have image := loaded e h.frame
  have ok15 := (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m15 := poke t.mem (c.frame+88) (StreamFree.index r.free)
  have fr15 : Same c s m15 := Same.writeAt e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image15 := loaded e fr15
  have ok16 := (e.reads (c.a.state+1312) (.inr (.inl (.config 1312 (by decide) (by decide)))))
  have get16 : peek m15 (c.a.state+1312) = word r.free.streams := by
    rw [readView]
    simp only [m15,writeView]
    rw [Unchanged.whole (p:=c.a.state+1312) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.config 1312 (by decide) (by decide)) hy)))]
    exact val15
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m15] at image in0 in3 in4 ok15 image15 ok16 get16
  let path : List (Fin 213) := [15, 16, 17, 18]
  have run : Located c.base t path ∧ trace t path = (tablesEvents c) ∧ (∀ o ∈ (tablesEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tablesEvents,m15,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok15,image15,ok16,get16]
  let u := roll t path
  have raw : u.mem = m15 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tablesEvents,m15,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok15,image15,ok16,get16]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+88) (StreamFree.index r.free)) := by
    rw [raw]
    simp only [m15,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (StreamFree.index r.free))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr15,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tablesEvents,m15,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok15,image15,ok16,get16]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tablesEvents,m15,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok15,image15,ok16,get16] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tablesEvents,m15,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok15,image15,ok16,get16]

theorem streamOffset (e : Boundary rights c s) {r : StreamKill.Request}
    (h : At c s t (c.base+95))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = word r.free.streams) :
    ∃ u, Segment rights c.base t (streamOffsetEvents c) u ∧ At c s u (c.base+98) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = (x + word r.free.streams) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = word r.free.streams := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 in4 in5
  let path : List (Fin 213) := [19]
  have run : Located c.base t path ∧ trace t path = (streamOffsetEvents c) ∧ (∀ o ∈ (streamOffsetEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5]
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
      streamOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamOffsetEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5]

theorem streamPointer (e : Boundary rights c s) {r : StreamKill.Request}
    (h : At c s t (c.base+98))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = StreamKill.slot r)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = word r.free.streams) :
    ∃ u, Segment rights c.base t (streamPointerEvents c) u ∧ At c s u (c.base+106) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+64) (StreamKill.slot r)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = (StreamKill.slot r + c.a.state) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = word r.free.streams := by
  have image := loaded e h.frame
  have ok20 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m20 := poke t.mem (c.frame+64) (StreamKill.slot r)
  have fr20 : Same c s m20 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image20 := loaded e fr20
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m20] at image in0 in3 in4 in5 ok20 image20
  let path : List (Fin 213) := [20, 21]
  have run : Located c.base t path ∧ trace t path = (streamPointerEvents c) ∧ (∀ o ∈ (streamPointerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamPointerEvents,m20,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok20,image20]
  let u := roll t path
  have raw : u.mem = m20 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamPointerEvents,m20,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok20,image20]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+64) (StreamKill.slot r)) := by
    rw [raw]
    simp only [m20,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (StreamKill.slot r))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr20,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamPointerEvents,m20,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok20,image20]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamPointerEvents,m20,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok20,image20] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamPointerEvents,m20,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok20,image20]

theorem following (e : Boundary rights c s) {r : StreamKill.Request}
    (h : At c s t (c.base+328))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (in5 : t.regs.r9 = word r.free.streams)
    (in7 : t.regs.r11 = r.free.next) :
    ∃ u, Segment rights c.base t (followingEvents c) u ∧ At c s u (c.base+351) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+112) ((((r.free.next * (368#64)) + word r.free.streams) + 120))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.stream r := by
  have image := loaded e h.frame
  have ok63 := (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m63 := poke t.mem (c.frame+112) ((((r.free.next * (368#64)) + word r.free.streams) + 120))
  have fr63 : Same c s m63 := Same.writeAt e h.frame (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m63] at image in0 in3 in5 in7 ok63
  let path : List (Fin 213) := [59, 60, 61, 62, 63]
  have run : Located c.base t path ∧ trace t path = (followingEvents c) ∧ (∀ o ∈ (followingEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      followingEvents,m63,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok63]
  let u := roll t path
  have raw : u.mem = m63 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      followingEvents,m63,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok63]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+112) ((((r.free.next * (368#64)) + word r.free.streams) + 120))) := by
    rw [raw]
    simp only [m63,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 112 (by decide) (by decide) (by decide) ((((r.free.next * (368#64)) + word r.free.streams) + 120)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr63,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      followingEvents,m63,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok63]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      followingEvents,m63,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok63] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      followingEvents,m63,
      h.ipAt,h.stack,h.live,image,in0,in3,in5,in7,ok63]


end Libp2p.ConnTeardown.X86_64
