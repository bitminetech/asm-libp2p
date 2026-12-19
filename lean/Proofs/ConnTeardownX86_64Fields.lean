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

theorem column (e : Boundary rights c s)
    (h : At c s t (c.base+742))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (val145 : (view t.mem).read64 (c.frame+64) = c.a.q.peer)
    (val148 : (view t.mem).read64 (c.a.state+1360) = y) :
    ∃ u, Segment rights c.base t (columnEvents c) u ∧ At c s u (c.base+765) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = (((x * c.a.q.peer) <<< 6) + y) := by
  have image := loaded e h.frame
  have ok147 := (e.reads (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  have get147 : peek t.mem (c.frame+64) = c.a.q.peer := by
    rw [readView]
    exact val145
  have ok150 := (e.reads (c.a.state+1360) (.inr (.inl (.config 1360 (by decide) (by decide)))))
  have get150 : peek t.mem (c.a.state+1360) = y := by
    rw [readView]
    exact val148
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 ok147 get147 ok150 get150
  let path : List (Fin 213) := [147, 148, 149, 150, 151]
  have run : Located c.base t path ∧ trace t path = (columnEvents c) ∧ (∀ o ∈ (columnEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      columnEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok147,get147,ok150,get150]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      columnEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok147,get147,ok150,get150]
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
      columnEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok147,get147,ok150,get150]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      columnEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok147,get147,ok150,get150] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      columnEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok147,get147,ok150,get150]

theorem downFields (e : Boundary rights c s)
    (h : At c s t (c.base+765))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (val151 : (view t.mem).read64 (c.a.state+1344) = y) :
    ∃ u, Segment rights c.base t (downFieldsEvents c) u ∧ At c s u (c.base+782) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+88) (x)).write64 (c.frame+96) (y)) ∧
      u.regs.rdi = c.a.state := by
  have image := loaded e h.frame
  have ok152 := (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m152 := poke t.mem (c.frame+88) (x)
  have fr152 : Same c s m152 := Same.writeAt e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image152 := loaded e fr152
  have ok153 := (e.reads (c.a.state+1344) (.inr (.inl (.config 1344 (by decide) (by decide)))))
  have get153 : peek m152 (c.a.state+1344) = y := by
    rw [readView]
    simp only [m152,writeView]
    rw [Unchanged.whole (p:=c.a.state+1344) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.config 1344 (by decide) (by decide)) hy)))]
    exact val151
  have ok154 := (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m154 := poke m152 (c.frame+96) (y)
  have fr154 : Same c s m154 := Same.writeAt e fr152 (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m152,m154] at image in0 in3 ok152 image152 ok153 get153 ok154
  let path : List (Fin 213) := [152, 153, 154]
  have run : Located c.base t path ∧ trace t path = (downFieldsEvents c) ∧ (∀ o ∈ (downFieldsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      downFieldsEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,in0,in3,ok152,image152,ok153,get153,ok154]
  let u := roll t path
  have raw : u.mem = m154 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      downFieldsEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,in0,in3,ok152,image152,ok153,get153,ok154]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+88) (x)).write64 (c.frame+96) (y)) := by
    rw [raw]
    simp only [m152,m154,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (x)) 96 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr154,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      downFieldsEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,in0,in3,ok152,image152,ok153,get153,ok154]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      downFieldsEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,in0,in3,ok152,image152,ok153,get153,ok154] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      downFieldsEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,in0,in3,ok152,image152,ok153,get153,ok154]

theorem peerField (e : Boundary rights c s)
    (h : At c s t (c.base+782))
    (in0 : t.regs.rdi = c.a.state)
    (val153 : (view t.mem).read64 (c.frame+56) = c.a.peer) :
    ∃ u, Segment rights c.base t (peerFieldEvents c) u ∧ At c s u (c.base+795) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+104) ((c.a.peer - c.a.state))) ∧
      u.regs.rdi = c.a.state := by
  have image := loaded e h.frame
  have ok155 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get155 : peek t.mem (c.frame+56) = c.a.peer := by
    rw [readView]
    exact val153
  have ok157 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m157 := poke t.mem (c.frame+104) ((c.a.peer - c.a.state))
  have fr157 : Same c s m157 := Same.writeAt e h.frame (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m157] at image in0 ok155 get155 ok157
  let path : List (Fin 213) := [155, 156, 157]
  have run : Located c.base t path ∧ trace t path = (peerFieldEvents c) ∧ (∀ o ∈ (peerFieldEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerFieldEvents,m157,
      h.ipAt,h.stack,h.live,image,in0,ok155,get155,ok157]
  let u := roll t path
  have raw : u.mem = m157 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerFieldEvents,m157,
      h.ipAt,h.stack,h.live,image,in0,ok155,get155,ok157]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+104) ((c.a.peer - c.a.state))) := by
    rw [raw]
    simp only [m157,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) ((c.a.peer - c.a.state)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr157,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerFieldEvents,m157,
      h.ipAt,h.stack,h.live,image,in0,ok155,get155,ok157]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerFieldEvents,m157,
      h.ipAt,h.stack,h.live,image,in0,ok155,get155,ok157] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerFieldEvents,m157,
      h.ipAt,h.stack,h.live,image,in0,ok155,get155,ok157]

theorem actionCursor (e : Boundary rights c s)
    (h : At c s t (c.base+904))
    (val180 : (view t.mem).read64 (c.a.actions+8) = word c.a.q.offset)
    (val181 : (view t.mem).read64 (c.a.actions+16) = word (c.a.q.used+32)) :
    ∃ u, Segment rights c.base t (actionCursorEvents c) u ∧ At c s u (c.base+920) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rcx = (c.a.actions + word c.a.q.offset) ∧
      u.regs.r10 = word (c.a.q.used+32) := by
  have image := loaded e h.frame
  have ok182 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get182 : peek t.mem (c.frame+24) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  have ok183 := (e.reads (c.a.actions+8) (.inr (.inl (.start))))
  have get183 : peek t.mem (c.a.actions+8) = word c.a.q.offset := by
    rw [readView]
    exact val180
  have ok184 := (e.reads (c.a.actions+16) (.inr (.inl (.used))))
  have get184 : peek t.mem (c.a.actions+16) = word (c.a.q.used+32) := by
    rw [readView]
    exact val181
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok182 get182 ok183 get183 ok184 get184
  let path : List (Fin 213) := [182, 183, 184, 185]
  have run : Located c.base t path ∧ trace t path = (actionCursorEvents c) ∧ (∀ o ∈ (actionCursorEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionCursorEvents,
      h.ipAt,h.stack,h.live,image,ok182,get182,ok183,get183,ok184,get184]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionCursorEvents,
      h.ipAt,h.stack,h.live,image,ok182,get182,ok183,get183,ok184,get184]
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
      actionCursorEvents,
      h.ipAt,h.stack,h.live,image,ok182,get182,ok183,get183,ok184,get184]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionCursorEvents,
      h.ipAt,h.stack,h.live,image,ok182,get182,ok183,get183,ok184,get184] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionCursorEvents,
      h.ipAt,h.stack,h.live,image,ok182,get182,ok183,get183,ok184,get184]

theorem actionBody (e : Boundary rights c s)
    (h : At c s t (c.base+920))
    (in3 : t.regs.rcx = x)
    (in6 : t.regs.r10 = y) :
    ∃ u, Segment rights c.base t (actionBodyEvents c) u ∧ At c s u (c.base+927) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rcx = ((x + y) - 32) := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in3 in6
  let path : List (Fin 213) := [186, 187]
  have run : Located c.base t path ∧ trace t path = (actionBodyEvents c) ∧ (∀ o ∈ (actionBodyEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionBodyEvents,
      h.ipAt,h.stack,h.live,image,in3,in6]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionBodyEvents,
      h.ipAt,h.stack,h.live,image,in3,in6]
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
      actionBodyEvents,
      h.ipAt,h.stack,h.live,image,in3,in6]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionBodyEvents,
      h.ipAt,h.stack,h.live,image,in3,in6] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionBodyEvents,
      h.ipAt,h.stack,h.live,image,in3,in6]


end Libp2p.ConnTeardown.X86_64
