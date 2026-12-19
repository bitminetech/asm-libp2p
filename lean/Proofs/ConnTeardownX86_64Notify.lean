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

theorem departure (e : Boundary rights c s)
    (h : At c s t (c.base+715))
    (val143 : (view t.mem).read64 (c.a.state+1352) = x) :
    ∃ u, Segment rights c.base t (departureEvents c) u ∧ At c s u (c.base+742) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+72) (c.a.q.now)).write64 (c.frame+80) (x)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x := by
  have image := loaded e h.frame
  have ok142 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get142 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok143 := (e.reads (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have get143 : peek t.mem (c.frame+32) = c.a.q.now := by
    rw [readView]
    exact h.saved.time
  have ok144 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m144 := poke t.mem (c.frame+72) (c.a.q.now)
  have fr144 : Same c s m144 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image144 := loaded e fr144
  have ok145 := (e.reads (c.a.state+1352) (.inr (.inl (.config 1352 (by decide) (by decide)))))
  have get145 : peek m144 (c.a.state+1352) = x := by
    rw [readView]
    simp only [m144,writeView]
    rw [Unchanged.whole (p:=c.a.state+1352) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.config 1352 (by decide) (by decide)) hy)))]
    exact val143
  have ok146 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m146 := poke m144 (c.frame+80) (x)
  have fr146 : Same c s m146 := Same.writeAt e fr144 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m144,m146] at image ok142 get142 ok143 get143 ok144 image144 ok145 get145 ok146
  let path : List (Fin 213) := [142, 143, 144, 145, 146]
  have run : Located c.base t path ∧ trace t path = (departureEvents c) ∧ (∀ o ∈ (departureEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      departureEvents,m144,m146,
      h.ipAt,h.stack,h.live,image,ok142,get142,ok143,get143,ok144,image144,ok145,get145,ok146]
  let u := roll t path
  have raw : u.mem = m146 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      departureEvents,m144,m146,
      h.ipAt,h.stack,h.live,image,ok142,get142,ok143,get143,ok144,image144,ok145,get145,ok146]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+72) (c.a.q.now)).write64 (c.frame+80) (x)) := by
    rw [raw]
    simp only [m144,m146,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (c.a.q.now)) 80 (by decide) (by decide) (by decide) (x))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr146,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      departureEvents,m144,m146,
      h.ipAt,h.stack,h.live,image,ok142,get142,ok143,get143,ok144,image144,ok145,get145,ok146]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      departureEvents,m144,m146,
      h.ipAt,h.stack,h.live,image,ok142,get142,ok143,get143,ok144,image144,ok145,get145,ok146] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      departureEvents,m144,m146,
      h.ipAt,h.stack,h.live,image,ok142,get142,ok143,get143,ok144,image144,ok145,get145,ok146]

theorem departArgs (e : Boundary rights c s)
    (h : At c s t (c.base+795))
    (in0 : t.regs.rdi = c.a.state) :
    ∃ u, Segment rights c.base t (departArgsEvents c) u ∧ At c s u (c.base+805) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+64 ∧
      u.regs.rdx = c.a.actions := by
  have image := loaded e h.frame
  have ok159 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get159 : peek t.mem (c.frame+24) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 ok159 get159
  let path : List (Fin 213) := [158, 159]
  have run : Located c.base t path ∧ trace t path = (departArgsEvents c) ∧ (∀ o ∈ (departArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      departArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok159,get159]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      departArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok159,get159]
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
      departArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok159,get159]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      departArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok159,get159] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      departArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok159,get159]

theorem timeTag (e : Boundary rights c s)
    (h : At c s t (c.base+927))
    (in3 : t.regs.rcx = c.a.record)
    (val188 : (view t.mem).read64 (c.a.connection+24) = c.a.q.tag) :
    ∃ u, Segment rights c.base t (timeTagEvents c) u ∧ At c s u (c.base+944) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rcx = c.a.record ∧
      u.regs.r9 = c.a.q.tag := by
  have addr : word (conn c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok188 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get188 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok189 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get189 : peek t.mem (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    exact h.saved.offset
  have ok191 := (e.reads (c.a.connection+24) (.inr (.inl (.connField 24 (by decide) (by decide)))))
  have get191 : peek t.mem (c.a.connection+24) = c.a.q.tag := by
    rw [readView]
    exact val188
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in3 ok188 get188 ok189 get189 ok191 get191
  let path : List (Fin 213) := [188, 189, 190, 191]
  have run : Located c.base t path ∧ trace t path = (timeTagEvents c) ∧ (∀ o ∈ (timeTagEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      timeTagEvents,addr,
      h.ipAt,h.stack,h.live,image,in3,ok188,get188,ok189,get189,ok191,get191]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      timeTagEvents,addr,
      h.ipAt,h.stack,h.live,image,in3,ok188,get188,ok189,get189,ok191,get191]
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
      timeTagEvents,addr,
      h.ipAt,h.stack,h.live,image,in3,ok188,get188,ok189,get189,ok191,get191]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      timeTagEvents,addr,
      h.ipAt,h.stack,h.live,image,in3,ok188,get188,ok189,get189,ok191,get191] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      timeTagEvents,addr,
      h.ipAt,h.stack,h.live,image,in3,ok188,get188,ok189,get189,ok191,get191]

theorem reasonArg (e : Boundary rights c s) (fits : ShellEvent.Fits (reservation c.a.q))
    (h : At c s t (c.base+944))
    (in3 : t.regs.rcx = c.a.record)
    (in5 : t.regs.r9 = c.a.q.tag) :
    ∃ u, Segment rights c.base t (reasonArgEvents c) u ∧ At c s u (c.base+948) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.record+16) (c.a.q.tag)) ∧
      u.regs.rcx = c.a.record := by
  have image := loaded e h.frame
  have ok192 := (e.writes (c.a.record+16) (.inr (.actionField fits 16 (by decide))))
  let m192 := poke t.mem (c.a.record+16) (c.a.q.tag)
  have fr192 : Same c s m192 := Same.writeAt e h.frame (.inr (.actionField fits 16 (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m192] at image in3 in5 ok192
  let path : List (Fin 213) := [192]
  have run : Located c.base t path ∧ trace t path = (reasonArgEvents c) ∧ (∀ o ∈ (reasonArgEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonArgEvents,m192,
      h.ipAt,h.stack,h.live,image,in3,in5,ok192]
  let u := roll t path
  have raw : u.mem = m192 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonArgEvents,m192,
      h.ipAt,h.stack,h.live,image,in3,in5,ok192]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.record+16) (c.a.q.tag)) := by
    rw [raw]
    simp only [m192,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.actionField fits 16 (by decide)) (c.a.q.tag))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr192,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonArgEvents,m192,
      h.ipAt,h.stack,h.live,image,in3,in5,ok192]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonArgEvents,m192,
      h.ipAt,h.stack,h.live,image,in3,in5,ok192] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonArgEvents,m192,
      h.ipAt,h.stack,h.live,image,in3,in5,ok192]

theorem reasonValue (e : Boundary rights c s) (fits : ShellEvent.Fits (reservation c.a.q))
    (h : At c s t (c.base+948))
    (in3 : t.regs.rcx = c.a.record) :
    ∃ u, Segment rights c.base t (reasonValueEvents c) u ∧ At c s u (c.base+957) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.record+24) (c.a.q.reason)) := by
  have image := loaded e h.frame
  have ok193 := (e.reads (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  have get193 : peek t.mem (c.frame+40) = c.a.q.reason := by
    rw [readView]
    exact h.saved.reason
  have ok194 := (e.writes (c.a.record+24) (.inr (.actionField fits 24 (by decide))))
  let m194 := poke t.mem (c.a.record+24) (c.a.q.reason)
  have fr194 : Same c s m194 := Same.writeAt e h.frame (.inr (.actionField fits 24 (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m194] at image in3 ok193 get193 ok194
  let path : List (Fin 213) := [193, 194]
  have run : Located c.base t path ∧ trace t path = (reasonValueEvents c) ∧ (∀ o ∈ (reasonValueEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonValueEvents,m194,
      h.ipAt,h.stack,h.live,image,in3,ok193,get193,ok194]
  let u := roll t path
  have raw : u.mem = m194 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonValueEvents,m194,
      h.ipAt,h.stack,h.live,image,in3,ok193,get193,ok194]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.record+24) (c.a.q.reason)) := by
    rw [raw]
    simp only [m194,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.actionField fits 24 (by decide)) (c.a.q.reason))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr194,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonValueEvents,m194,
      h.ipAt,h.stack,h.live,image,in3,ok193,get193,ok194]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonValueEvents,m194,
      h.ipAt,h.stack,h.live,image,in3,ok193,get193,ok194] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonValueEvents,m194,
      h.ipAt,h.stack,h.live,image,in3,ok193,get193,ok194]


end Libp2p.ConnTeardown.X86_64
