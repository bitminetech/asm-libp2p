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

theorem readFlags (e : Boundary rights c s)
    (h : At c s t (c.base+815))
    (in4 : t.regs.r8 = c.a.connection)
    (val161 : (view t.mem).read64 (c.a.connection+8) = c.a.q.flags) :
    ∃ u, Segment rights c.base t (readFlagsEvents c) u ∧ At c s u (c.base+826) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rcx = c.a.q.flags ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = (c.a.q.flags &&& 1) := by
  have image := loaded e h.frame
  have ok162 := (e.reads (c.a.connection+8) (.inr (.inl (.connField 8 (by decide) (by decide)))))
  have get162 : peek t.mem (c.a.connection+8) = c.a.q.flags := by
    rw [readView]
    exact val161
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok162 get162
  let path : List (Fin 213) := [162, 163, 164]
  have run : Located c.base t path ∧ trace t path = (readFlagsEvents c) ∧ (∀ o ∈ (readFlagsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readFlagsEvents,
      h.ipAt,h.stack,h.live,image,in4,ok162,get162]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readFlagsEvents,
      h.ipAt,h.stack,h.live,image,in4,ok162,get162]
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
      readFlagsEvents,
      h.ipAt,h.stack,h.live,image,in4,ok162,get162]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readFlagsEvents,
      h.ipAt,h.stack,h.live,image,in4,ok162,get162] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readFlagsEvents,
      h.ipAt,h.stack,h.live,image,in4,ok162,get162]

theorem reported (e : Boundary rights c s)
    (h : At c s t (c.base+832))
    (in3 : t.regs.rcx = c.a.q.flags)
    (in4 : t.regs.r8 = c.a.connection) :
    ∃ u, Segment rights c.base t (reportedEvents c) u ∧ At c s u (c.base+842) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rcx = c.a.q.flags ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = (c.a.q.flags &&& 256) := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in3 in4
  let path : List (Fin 213) := [167, 168]
  have run : Located c.base t path ∧ trace t path = (reportedEvents c) ∧ (∀ o ∈ (reportedEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reportedEvents,
      h.ipAt,h.stack,h.live,image,in3,in4]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reportedEvents,
      h.ipAt,h.stack,h.live,image,in3,in4]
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
      reportedEvents,
      h.ipAt,h.stack,h.live,image,in3,in4]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reportedEvents,
      h.ipAt,h.stack,h.live,image,in3,in4] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reportedEvents,
      h.ipAt,h.stack,h.live,image,in3,in4]

theorem mark (e : Boundary rights c s)
    (h : At c s t (c.base+848))
    (in3 : t.regs.rcx = c.a.q.flags)
    (in4 : t.regs.r8 = c.a.connection) :
    ∃ u, Segment rights c.base t (markEvents c) u ∧ At c s u (c.base+859) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+8) ((c.a.q.flags ||| 256))) := by
  have image := loaded e h.frame
  have ok172 := (e.writes (c.a.connection+8) (.inr (.connField 8 (by decide) (by decide))))
  let m172 := poke t.mem (c.a.connection+8) ((c.a.q.flags ||| 256))
  have fr172 : Same c s m172 := Same.writeAt e h.frame (.inr (.connField 8 (by decide) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m172] at image in3 in4 ok172
  let path : List (Fin 213) := [171, 172]
  have run : Located c.base t path ∧ trace t path = (markEvents c) ∧ (∀ o ∈ (markEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markEvents,m172,
      h.ipAt,h.stack,h.live,image,in3,in4,ok172]
  let u := roll t path
  have raw : u.mem = m172 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markEvents,m172,
      h.ipAt,h.stack,h.live,image,in3,in4,ok172]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+8) ((c.a.q.flags ||| 256))) := by
    rw [raw]
    simp only [m172,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.connField 8 (by decide) (by decide)) ((c.a.q.flags ||| 256)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr172,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markEvents,m172,
      h.ipAt,h.stack,h.live,image,in3,in4,ok172]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markEvents,m172,
      h.ipAt,h.stack,h.live,image,in3,in4,ok172] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markEvents,m172,
      h.ipAt,h.stack,h.live,image,in3,in4,ok172]

theorem sizeArg (e : Boundary rights c s)
    (h : At c s t (c.base+859)) :
    ∃ u, Segment rights c.base t (sizeArgEvents c) u ∧ At c s u (c.base+883) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+64) ((32#64))).write64 (c.frame+72) ((9#64))) := by
  have image := loaded e h.frame
  have ok174 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m174 := poke t.mem (c.frame+64) ((32#64))
  have fr174 : Same c s m174 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image174 := loaded e fr174
  have ok176 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m176 := poke m174 (c.frame+72) ((9#64))
  have fr176 : Same c s m176 := Same.writeAt e fr174 (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m174,m176] at image ok174 image174 ok176
  let path : List (Fin 213) := [173, 174, 175, 176]
  have run : Located c.base t path ∧ trace t path = (sizeArgEvents c) ∧ (∀ o ∈ (sizeArgEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sizeArgEvents,m174,m176,
      h.ipAt,h.stack,h.live,image,ok174,image174,ok176]
  let u := roll t path
  have raw : u.mem = m176 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sizeArgEvents,m174,m176,
      h.ipAt,h.stack,h.live,image,ok174,image174,ok176]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+64) ((32#64))).write64 (c.frame+72) ((9#64))) := by
    rw [raw]
    simp only [m174,m176,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) ((32#64))) 72 (by decide) (by decide) (by decide) ((9#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr176,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sizeArgEvents,m174,m176,
      h.ipAt,h.stack,h.live,image,ok174,image174,ok176]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sizeArgEvents,m174,m176,
      h.ipAt,h.stack,h.live,image,ok174,image174,ok176] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sizeArgEvents,m174,m176,
      h.ipAt,h.stack,h.live,image,ok174,image174,ok176]

theorem reserveArgs (e : Boundary rights c s)
    (h : At c s t (c.base+883)) :
    ∃ u, Segment rights c.base t (reserveArgsEvents c) u ∧ At c s u (c.base+893) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.actions ∧
      u.regs.rsi = c.frame+64 := by
  have image := loaded e h.frame
  have ok177 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get177 : peek t.mem (c.frame+24) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok177 get177
  let path : List (Fin 213) := [177, 178]
  have run : Located c.base t path ∧ trace t path = (reserveArgsEvents c) ∧ (∀ o ∈ (reserveArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reserveArgsEvents,
      h.ipAt,h.stack,h.live,image,ok177,get177]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reserveArgsEvents,
      h.ipAt,h.stack,h.live,image,ok177,get177]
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
      reserveArgsEvents,
      h.ipAt,h.stack,h.live,image,ok177,get177]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reserveArgsEvents,
      h.ipAt,h.stack,h.live,image,ok177,get177] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reserveArgsEvents,
      h.ipAt,h.stack,h.live,image,ok177,get177]


end Libp2p.ConnTeardown.X86_64
