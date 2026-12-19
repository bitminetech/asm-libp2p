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

theorem allocations (e : Boundary rights c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+106))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = word r.free.streams)
    (val21 : (view t.mem).read64 (c.a.stream r+312) = r.free.rpc.offset)
    (val23 : (view t.mem).read64 (c.a.stream r+288) = r.free.proposals.offset) :
    ∃ u, Segment rights c.base t (allocationsEvents c r) u ∧ At c s u (c.base+130) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+72) (r.free.rpc.offset)).write64 (c.frame+80) (r.free.proposals.offset)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.stream r ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = word r.free.streams := by
  have image := loaded e h.frame
  have ok22 := (e.reads (c.a.stream r+312) (.inr (.inl (.streamField r member 312 (by decide) (by decide)))))
  have get22 : peek t.mem (c.a.stream r+312) = r.free.rpc.offset := by
    rw [readView]
    exact val21
  have ok23 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m23 := poke t.mem (c.frame+72) (r.free.rpc.offset)
  have fr23 : Same c s m23 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image23 := loaded e fr23
  have ok24 := (e.reads (c.a.stream r+288) (.inr (.inl (.streamField r member 288 (by decide) (by decide)))))
  have get24 : peek m23 (c.a.stream r+288) = r.free.proposals.offset := by
    rw [readView]
    simp only [m23,writeView]
    rw [Unchanged.whole (p:=c.a.stream r+288) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 288 (by decide) (by decide)) hy)))]
    exact val23
  have ok25 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m25 := poke m23 (c.frame+80) (r.free.proposals.offset)
  have fr25 : Same c s m25 := Same.writeAt e fr23 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m23,m25] at image in0 in3 in4 in5 ok22 get22 ok23 image23 ok24 get24 ok25
  let path : List (Fin 213) := [22, 23, 24, 25]
  have run : Located c.base t path ∧ trace t path = (allocationsEvents c r) ∧ (∀ o ∈ (allocationsEvents c r), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      allocationsEvents,m23,m25,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok22,get22,ok23,image23,ok24,get24,ok25]
  let u := roll t path
  have raw : u.mem = m25 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      allocationsEvents,m23,m25,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok22,get22,ok23,image23,ok24,get24,ok25]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+72) (r.free.rpc.offset)).write64 (c.frame+80) (r.free.proposals.offset)) := by
    rw [raw]
    simp only [m23,m25,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (r.free.rpc.offset)) 80 (by decide) (by decide) (by decide) (r.free.proposals.offset))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr25,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      allocationsEvents,m23,m25,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok22,get22,ok23,image23,ok24,get24,ok25]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      allocationsEvents,m23,m25,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok22,get22,ok23,image23,ok24,get24,ok25] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      allocationsEvents,m23,m25,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok22,get22,ok23,image23,ok24,get24,ok25]

theorem owner (e : Boundary rights c s) {r : StreamKill.Request}
    (h : At c s t (c.base+130))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = word r.free.streams) :
    ∃ u, Segment rights c.base t (ownerEvents c) u ∧ At c s u (c.base+152) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+96) (word (conn c.a.q))).write64 (c.frame+104) ((word (conn c.a.q) + 1520))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.stream r ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = word r.free.streams := by
  have image := loaded e h.frame
  have ok26 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get26 : peek t.mem (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    exact h.saved.offset
  have ok27 := (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m27 := poke t.mem (c.frame+96) (word (conn c.a.q))
  have fr27 : Same c s m27 := Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have image27 := loaded e fr27
  have ok29 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m29 := poke m27 (c.frame+104) ((word (conn c.a.q) + 1520))
  have fr29 : Same c s m29 := Same.writeAt e fr27 (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m27,m29] at image in0 in3 in4 in5 ok26 get26 ok27 image27 ok29
  let path : List (Fin 213) := [26, 27, 28, 29]
  have run : Located c.base t path ∧ trace t path = (ownerEvents c) ∧ (∀ o ∈ (ownerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ownerEvents,m27,m29,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok26,get26,ok27,image27,ok29]
  let u := roll t path
  have raw : u.mem = m29 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ownerEvents,m27,m29,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok26,get26,ok27,image27,ok29]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+96) (word (conn c.a.q))).write64 (c.frame+104) ((word (conn c.a.q) + 1520))) := by
    rw [raw]
    simp only [m27,m29,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word (conn c.a.q))) 104 (by decide) (by decide) (by decide) ((word (conn c.a.q) + 1520)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr29,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ownerEvents,m27,m29,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok26,get26,ok27,image27,ok29]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ownerEvents,m27,m29,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok26,get26,ok27,image27,ok29] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ownerEvents,m27,m29,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok26,get26,ok27,image27,ok29]

theorem counts (e : Boundary rights c s) {r : StreamKill.Request}
    (h : At c s t (c.base+152))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = word r.free.streams)
    (val29 : (view t.mem).read64 (c.a.connection+1528) = r.free.live)
    (val31 : (view t.mem).read64 (c.a.connection+1544) = r.free.cursor) :
    ∃ u, Segment rights c.base t (countsEvents c) u ∧ At c s u (c.base+182) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+176) (r.free.live)).write64 (c.frame+184) (r.free.cursor)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.stream r ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = word r.free.streams := by
  have image := loaded e h.frame
  have ok30 := (e.reads (c.a.connection+1528) (.inr (.inl (.connField 1528 (by decide) (by decide)))))
  have get30 : peek t.mem (c.a.connection+1528) = r.free.live := by
    rw [readView]
    exact val29
  have ok31 := (e.writes (c.frame+176) (.inl ⟨176,by decide,by decide,by decide,rfl⟩))
  let m31 := poke t.mem (c.frame+176) (r.free.live)
  have fr31 : Same c s m31 := Same.writeAt e h.frame (.inl ⟨176,by decide,by decide,by decide,rfl⟩) _
  have image31 := loaded e fr31
  have ok32 := (e.reads (c.a.connection+1544) (.inr (.inl (.connField 1544 (by decide) (by decide)))))
  have get32 : peek m31 (c.a.connection+1544) = r.free.cursor := by
    rw [readView]
    simp only [m31,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+176) (fun y hx hy => e.stackApart y (e.slot _ ⟨176,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.connField 1544 (by decide) (by decide)) hy)))]
    exact val31
  have ok33 := (e.writes (c.frame+184) (.inl ⟨184,by decide,by decide,by decide,rfl⟩))
  let m33 := poke m31 (c.frame+184) (r.free.cursor)
  have fr33 : Same c s m33 := Same.writeAt e fr31 (.inl ⟨184,by decide,by decide,by decide,rfl⟩) _
  simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m31,m33] at image in0 in3 in4 in5 ok30 get30 ok31 image31 ok32 get32 ok33
  let path : List (Fin 213) := [30, 31, 32, 33]
  have run : Located c.base t path ∧ trace t path = (countsEvents c) ∧ (∀ o ∈ (countsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      countsEvents,m31,m33,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok30,get30,ok31,image31,ok32,get32,ok33]
  let u := roll t path
  have raw : u.mem = m33 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      countsEvents,m31,m33,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok30,get30,ok31,image31,ok32,get32,ok33]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+176) (r.free.live)).write64 (c.frame+184) (r.free.cursor)) := by
    rw [raw]
    simp only [m31,m33,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 176 (by decide) (by decide) (by decide) (r.free.live)) 184 (by decide) (by decide) (by decide) (r.free.cursor))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr33,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      countsEvents,m31,m33,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok30,get30,ok31,image31,ok32,get32,ok33]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      countsEvents,m31,m33,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok30,get30,ok31,image31,ok32,get32,ok33] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      countsEvents,m31,m33,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok30,get30,ok31,image31,ok32,get32,ok33]

theorem metadata (e : Boundary rights c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+182))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = word r.free.streams)
    (val33 : (view t.mem).read64 (c.a.connection+1464) = r.free.current)
    (val35 : (view t.mem).read64 (c.a.stream r+24) = r.reset.flags) :
    ∃ u, Segment rights c.base t (metadataEvents c r) u ∧ At c s u (c.base+209) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+192) (r.free.current)).write64 (c.frame+128) (r.reset.flags)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.stream r ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = word r.free.streams := by
  have image := loaded e h.frame
  have ok34 := (e.reads (c.a.connection+1464) (.inr (.inl (.connField 1464 (by decide) (by decide)))))
  have get34 : peek t.mem (c.a.connection+1464) = r.free.current := by
    rw [readView]
    exact val33
  have ok35 := (e.writes (c.frame+192) (.inl ⟨192,by decide,by decide,by decide,rfl⟩))
  let m35 := poke t.mem (c.frame+192) (r.free.current)
  have fr35 : Same c s m35 := Same.writeAt e h.frame (.inl ⟨192,by decide,by decide,by decide,rfl⟩) _
  have image35 := loaded e fr35
  have ok36 := (e.reads (c.a.stream r+24) (.inr (.inl (.streamField r member 24 (by decide) (by decide)))))
  have get36 : peek m35 (c.a.stream r+24) = r.reset.flags := by
    rw [readView]
    simp only [m35,writeView]
    rw [Unchanged.whole (p:=c.a.stream r+24) (keepStore _ _ (p:=c.frame+192) (fun y hx hy => e.stackApart y (e.slot _ ⟨192,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 24 (by decide) (by decide)) hy)))]
    exact val35
  have ok37 := (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m37 := poke m35 (c.frame+128) (r.reset.flags)
  have fr37 : Same c s m37 := Same.writeAt e fr35 (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m35,m37] at image in0 in3 in4 in5 ok34 get34 ok35 image35 ok36 get36 ok37
  let path : List (Fin 213) := [34, 35, 36, 37]
  have run : Located c.base t path ∧ trace t path = (metadataEvents c r) ∧ (∀ o ∈ (metadataEvents c r), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      metadataEvents,m35,m37,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok34,get34,ok35,image35,ok36,get36,ok37]
  let u := roll t path
  have raw : u.mem = m37 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      metadataEvents,m35,m37,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok34,get34,ok35,image35,ok36,get36,ok37]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+192) (r.free.current)).write64 (c.frame+128) (r.reset.flags)) := by
    rw [raw]
    simp only [m35,m37,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 192 (by decide) (by decide) (by decide) (r.free.current)) 128 (by decide) (by decide) (by decide) (r.reset.flags))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr37,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      metadataEvents,m35,m37,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok34,get34,ok35,image35,ok36,get36,ok37]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      metadataEvents,m35,m37,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok34,get34,ok35,image35,ok36,get36,ok37] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      metadataEvents,m35,m37,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok34,get34,ok35,image35,ok36,get36,ok37]

theorem queue (e : Boundary rights c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+209))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = word r.free.streams)
    (val37 : (view t.mem).read64 (c.a.stream r+96) = r.free.tail)
    (val39 : (view t.mem).read64 (c.a.stream r+104) = r.free.bytes) :
    ∃ u, Segment rights c.base t (queueEvents c r) u ∧ At c s u (c.base+233) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+136) (r.free.tail)).write64 (c.frame+144) (r.free.bytes)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.stream r ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = word r.free.streams := by
  have image := loaded e h.frame
  have ok38 := (e.reads (c.a.stream r+96) (.inr (.inl (.streamField r member 96 (by decide) (by decide)))))
  have get38 : peek t.mem (c.a.stream r+96) = r.free.tail := by
    rw [readView]
    exact val37
  have ok39 := (e.writes (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  let m39 := poke t.mem (c.frame+136) (r.free.tail)
  have fr39 : Same c s m39 := Same.writeAt e h.frame (.inl ⟨136,by decide,by decide,by decide,rfl⟩) _
  have image39 := loaded e fr39
  have ok40 := (e.reads (c.a.stream r+104) (.inr (.inl (.streamField r member 104 (by decide) (by decide)))))
  have get40 : peek m39 (c.a.stream r+104) = r.free.bytes := by
    rw [readView]
    simp only [m39,writeView]
    rw [Unchanged.whole (p:=c.a.stream r+104) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 104 (by decide) (by decide)) hy)))]
    exact val39
  have ok41 := (e.writes (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  let m41 := poke m39 (c.frame+144) (r.free.bytes)
  have fr41 : Same c s m41 := Same.writeAt e fr39 (.inl ⟨144,by decide,by decide,by decide,rfl⟩) _
  simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m39,m41] at image in0 in3 in4 in5 ok38 get38 ok39 image39 ok40 get40 ok41
  let path : List (Fin 213) := [38, 39, 40, 41]
  have run : Located c.base t path ∧ trace t path = (queueEvents c r) ∧ (∀ o ∈ (queueEvents c r), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      queueEvents,m39,m41,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok38,get38,ok39,image39,ok40,get40,ok41]
  let u := roll t path
  have raw : u.mem = m41 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      queueEvents,m39,m41,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok38,get38,ok39,image39,ok40,get40,ok41]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+136) (r.free.tail)).write64 (c.frame+144) (r.free.bytes)) := by
    rw [raw]
    simp only [m39,m41,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 136 (by decide) (by decide) (by decide) (r.free.tail)) 144 (by decide) (by decide) (by decide) (r.free.bytes))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr41,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      queueEvents,m39,m41,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok38,get38,ok39,image39,ok40,get40,ok41]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      queueEvents,m39,m41,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok38,get38,ok39,image39,ok40,get40,ok41] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      queueEvents,m39,m41,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,in5,ok38,get38,ok39,image39,ok40,get40,ok41]


end Libp2p.ConnTeardown.X86_64
