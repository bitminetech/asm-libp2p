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

theorem readKind (e : Boundary rights c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+351))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (val65 : (view t.mem).read64 (c.a.stream r+32) = r.kind) :
    ∃ u, Segment rights c.base t (readKindEvents c r) u ∧ At c s u (c.base+371) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+120) ((0#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.stream r ∧
      u.regs.r10 = (r.kind - 1) := by
  have image := loaded e h.frame
  have ok65 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m65 := poke t.mem (c.frame+120) ((0#64))
  have fr65 : Same c s m65 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image65 := loaded e fr65
  have ok66 := (e.reads (c.a.stream r+32) (.inr (.inl (.streamField r member 32 (by decide) (by decide)))))
  have get66 : peek m65 (c.a.stream r+32) = r.kind := by
    rw [readView]
    simp only [m65,writeView]
    rw [Unchanged.whole (p:=c.a.stream r+32) (keepStore _ _ (p:=c.frame+120) (fun y hx hy => e.stackApart y (e.slot _ ⟨120,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 32 (by decide) (by decide)) hy)))]
    exact val65
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m65] at image in0 in3 ok65 image65 ok66 get66
  let path : List (Fin 213) := [64, 65, 66, 67]
  have run : Located c.base t path ∧ trace t path = (readKindEvents c r) ∧ (∀ o ∈ (readKindEvents c r), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readKindEvents,m65,
      h.ipAt,h.stack,h.live,image,in0,in3,ok65,image65,ok66,get66]
  let u := roll t path
  have raw : u.mem = m65 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readKindEvents,m65,
      h.ipAt,h.stack,h.live,image,in0,in3,ok65,image65,ok66,get66]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+120) ((0#64))) := by
    rw [raw]
    simp only [m65,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr65,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readKindEvents,m65,
      h.ipAt,h.stack,h.live,image,in0,in3,ok65,image65,ok66,get66]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readKindEvents,m65,
      h.ipAt,h.stack,h.live,image,in0,in3,ok65,image65,ok66,get66] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readKindEvents,m65,
      h.ipAt,h.stack,h.live,image,in0,in3,ok65,image65,ok66,get66]

theorem readPeer (e : Boundary rights c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+377))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.stream r)
    (val68 : (view t.mem).read64 (c.a.stream r+56) = r.free.peer) :
    ∃ u, Segment rights c.base t (readPeerEvents c r) u ∧ At c s u (c.base+381) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r10 = r.free.peer := by
  have image := loaded e h.frame
  have ok70 := (e.reads (c.a.stream r+56) (.inr (.inl (.streamField r member 56 (by decide) (by decide)))))
  have get70 : peek t.mem (c.a.stream r+56) = r.free.peer := by
    rw [readView]
    exact val68
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 ok70 get70
  let path : List (Fin 213) := [70]
  have run : Located c.base t path ∧ trace t path = (readPeerEvents c r) ∧ (∀ o ∈ (readPeerEvents c r), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok70,get70]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok70,get70]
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
      readPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok70,get70]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok70,get70] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok70,get70]

theorem outgoing (e : Boundary rights c s) {r : StreamKill.Request} (member : Member c.a.q r) (present : word (StreamFree.gossip r.free) ≠ 0)
    (h : At c s t (c.base+416))
    (in0 : t.regs.rdi = c.a.state)
    (in6 : t.regs.r10 = c.a.row r)
    (val76 : (view t.mem).read64 (c.a.row r+80) = r.free.outbound)
    (val78 : (view t.mem).read64 (c.a.row r+88) = r.free.inbound) :
    ∃ u, Segment rights c.base t (outgoingEvents c r) u ∧ At c s u (c.base+440) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+200) (r.free.outbound)).write64 (c.frame+208) (r.free.inbound)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r10 = c.a.row r := by
  have image := loaded e h.frame
  have ok79 := (e.reads (c.a.row r+80) (.inr (.inl (.rowField r member present 80 (by decide) (by decide)))))
  have get79 : peek t.mem (c.a.row r+80) = r.free.outbound := by
    rw [readView]
    exact val76
  have ok80 := (e.writes (c.frame+200) (.inl ⟨200,by decide,by decide,by decide,rfl⟩))
  let m80 := poke t.mem (c.frame+200) (r.free.outbound)
  have fr80 : Same c s m80 := Same.writeAt e h.frame (.inl ⟨200,by decide,by decide,by decide,rfl⟩) _
  have image80 := loaded e fr80
  have ok81 := (e.reads (c.a.row r+88) (.inr (.inl (.rowField r member present 88 (by decide) (by decide)))))
  have get81 : peek m80 (c.a.row r+88) = r.free.inbound := by
    rw [readView]
    simp only [m80,writeView]
    rw [Unchanged.whole (p:=c.a.row r+88) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.rowField r member present 88 (by decide) (by decide)) hy)))]
    exact val78
  have ok82 := (e.writes (c.frame+208) (.inl ⟨208,by decide,by decide,by decide,rfl⟩))
  let m82 := poke m80 (c.frame+208) (r.free.inbound)
  have fr82 : Same c s m82 := Same.writeAt e fr80 (.inl ⟨208,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m80,m82] at image in0 in6 ok79 get79 ok80 image80 ok81 get81 ok82
  let path : List (Fin 213) := [79, 80, 81, 82]
  have run : Located c.base t path ∧ trace t path = (outgoingEvents c r) ∧ (∀ o ∈ (outgoingEvents c r), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      outgoingEvents,m80,m82,
      h.ipAt,h.stack,h.live,image,in0,in6,ok79,get79,ok80,image80,ok81,get81,ok82]
  let u := roll t path
  have raw : u.mem = m82 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      outgoingEvents,m80,m82,
      h.ipAt,h.stack,h.live,image,in0,in6,ok79,get79,ok80,image80,ok81,get81,ok82]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+200) (r.free.outbound)).write64 (c.frame+208) (r.free.inbound)) := by
    rw [raw]
    simp only [m80,m82,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 200 (by decide) (by decide) (by decide) (r.free.outbound)) 208 (by decide) (by decide) (by decide) (r.free.inbound))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr82,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      outgoingEvents,m80,m82,
      h.ipAt,h.stack,h.live,image,in0,in6,ok79,get79,ok80,image80,ok81,get81,ok82]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      outgoingEvents,m80,m82,
      h.ipAt,h.stack,h.live,image,in0,in6,ok79,get79,ok80,image80,ok81,get81,ok82] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      outgoingEvents,m80,m82,
      h.ipAt,h.stack,h.live,image,in0,in6,ok79,get79,ok80,image80,ok81,get81,ok82]

theorem ready (e : Boundary rights c s) {r : StreamKill.Request} (member : Member c.a.q r) (present : word (StreamFree.gossip r.free) ≠ 0)
    (h : At c s t (c.base+440))
    (in0 : t.regs.rdi = c.a.state)
    (in6 : t.regs.r10 = c.a.row r)
    (val80 : (view t.mem).read64 (c.a.row r+72) = r.free.flags) :
    ∃ u, Segment rights c.base t (readyEvents c r) u ∧ At c s u (c.base+452) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+216) (r.free.flags)) ∧
      u.regs.rdi = c.a.state := by
  have image := loaded e h.frame
  have ok83 := (e.reads (c.a.row r+72) (.inr (.inl (.rowField r member present 72 (by decide) (by decide)))))
  have get83 : peek t.mem (c.a.row r+72) = r.free.flags := by
    rw [readView]
    exact val80
  have ok84 := (e.writes (c.frame+216) (.inl ⟨216,by decide,by decide,by decide,rfl⟩))
  let m84 := poke t.mem (c.frame+216) (r.free.flags)
  have fr84 : Same c s m84 := Same.writeAt e h.frame (.inl ⟨216,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m84] at image in0 in6 ok83 get83 ok84
  let path : List (Fin 213) := [83, 84]
  have run : Located c.base t path ∧ trace t path = (readyEvents c r) ∧ (∀ o ∈ (readyEvents c r), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readyEvents,m84,
      h.ipAt,h.stack,h.live,image,in0,in6,ok83,get83,ok84]
  let u := roll t path
  have raw : u.mem = m84 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readyEvents,m84,
      h.ipAt,h.stack,h.live,image,in0,in6,ok83,get83,ok84]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+216) (r.free.flags)) := by
    rw [raw]
    simp only [m84,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 216 (by decide) (by decide) (by decide) (r.free.flags))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr84,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readyEvents,m84,
      h.ipAt,h.stack,h.live,image,in0,in6,ok83,get83,ok84]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readyEvents,m84,
      h.ipAt,h.stack,h.live,image,in0,in6,ok83,get83,ok84] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readyEvents,m84,
      h.ipAt,h.stack,h.live,image,in0,in6,ok83,get83,ok84]

theorem killArgs (e : Boundary rights c s)
    (h : At c s t (c.base+452))
    (in0 : t.regs.rdi = c.a.state) :
    ∃ u, Segment rights c.base t (killArgsEvents c) u ∧ At c s u (c.base+462) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+64 ∧
      u.regs.rdx = c.a.actions := by
  have image := loaded e h.frame
  have ok86 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get86 : peek t.mem (c.frame+24) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 ok86 get86
  let path : List (Fin 213) := [85, 86]
  have run : Located c.base t path ∧ trace t path = (killArgsEvents c) ∧ (∀ o ∈ (killArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      killArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok86,get86]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      killArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok86,get86]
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
      killArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok86,get86]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      killArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok86,get86] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      killArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok86,get86]


end Libp2p.ConnTeardown.X86_64
