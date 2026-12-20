import Models.RpcMsgX86_64ExtraEvents
import Proofs.RpcMsgX86_64Scratch

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem scoreArgs (e : Boundary rights c s)
    (h : At c s t (c.base+613))
    (in0 : t.regs.rdi = c.a.state)
    (fit120 : c.a.readWord (c.a.input))
    (val111 : (view t.mem).read64 (c.a.input) = word c.a.q.peer)
    (val113 : (view t.mem).read64 (c.frame+464) = x) :
    ∃ u, Segment rights c.base t (scoreArgsEvents c) u ∧ At c s u (c.base+656) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+96) (word c.a.q.peer)).write64 (c.frame+104) (x)).write64 (c.frame+112) ((1#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+96 := by
  have image := loaded e h.frame
  have ok119 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get119 : peek t.mem (c.frame+24) = c.a.input := by
    rw [readView]
    exact h.saved.input
  have ok120 := (e.reads (c.a.input) (.inr (.inl fit120)))
  have get120 : peek t.mem (c.a.input) = word c.a.q.peer := by
    rw [readView]
    exact val111
  have ok121 := (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m121 := poke t.mem (c.frame+96) (word c.a.q.peer)
  have fr121 : Same c s m121 := Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have image121 := loaded e fr121
  have ok122 := (e.reads (c.frame+464) (.inl ⟨464,by decide,by decide,by decide,rfl⟩))
  have get122 : peek m121 (c.frame+464) = x := by
    rw [readView]
    simp only [m121,writeView]
    rw [savedWord e _ (c.frame+96) (c.frame+464) _ ⟨96,by decide,by decide,by decide,rfl⟩ ⟨464,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val113
  have ok123 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m123 := poke m121 (c.frame+104) (x)
  have fr123 : Same c s m123 := Same.writeAt e fr121 (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  have image123 := loaded e fr123
  have ok125 := (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m125 := poke m123 (c.frame+112) ((1#64))
  have fr125 : Same c s m125 := Same.writeAt e fr123 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  have image125 := loaded e fr125
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m121,m123,m125] at image in0 ok119 get119 ok120 get120 ok121 image121 ok122 get122 ok123 image123 ok125 image125
  let path : List (Fin 250) := [119, 120, 121, 122, 123, 124, 125, 126]
  have run : Located c.base t path ∧ trace t path = (scoreArgsEvents c) ∧ (∀ o ∈ (scoreArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      scoreArgsEvents,m121,m123,m125,
      h.ipAt,h.stack,h.live,image,in0,ok119,get119,ok120,get120,ok121,image121,ok122,get122,ok123,image123,ok125,image125]
  let u := roll t path
  have raw : u.mem = m125 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      scoreArgsEvents,m121,m123,m125,
      h.ipAt,h.stack,h.live,image,in0,ok119,get119,ok120,get120,ok121,image121,ok122,get122,ok123,image123,ok125,image125]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+96) (word c.a.q.peer)).write64 (c.frame+104) (x)).write64 (c.frame+112) ((1#64))) := by
    rw [raw]
    simp only [m121,m123,m125,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word c.a.q.peer)) 104 (by decide) (by decide) (by decide) (x)) 112 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr125,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      scoreArgsEvents,m121,m123,m125,
      h.ipAt,h.stack,h.live,image,in0,ok119,get119,ok120,get120,ok121,image121,ok122,get122,ok123,image123,ok125,image125]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      scoreArgsEvents,m121,m123,m125,
      h.ipAt,h.stack,h.live,image,in0,ok119,get119,ok120,get120,ok121,image121,ok122,get122,ok123,image123,ok125,image125] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      scoreArgsEvents,m121,m123,m125,
      h.ipAt,h.stack,h.live,image,in0,ok119,get119,ok120,get120,ok121,image121,ok122,get122,ok123,image123,ok125,image125]


theorem freeArgs (e : Boundary rights c s)
    (h : At c s t (c.base+666))
    (in0 : t.regs.rdi = c.a.state)
    (fit129 : c.a.readWord (c.a.state+1424))
    (val121 : (view t.mem).read64 (c.a.state+1424) = word c.a.q.pending)
    (fit131 : c.a.readWord (c.a.state+1432))
    (val123 : (view t.mem).read64 (c.a.state+1432) = word c.a.q.heads.length) :
    ∃ u, Segment rights c.base t (freeArgsEvents c) u ∧ At c s u (c.base+690) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = (0#64) ∧
      u.regs.r9 = (word c.a.q.pending + c.a.state) ∧
      u.regs.r10 = word c.a.q.heads.length := by
  have image := loaded e h.frame
  have ok129 := (e.reads (c.a.state+1424) (.inr (.inl fit129)))
  have get129 : peek t.mem (c.a.state+1424) = word c.a.q.pending := by
    rw [readView]
    exact val121
  have ok131 := (e.reads (c.a.state+1432) (.inr (.inl fit131)))
  have get131 : peek t.mem (c.a.state+1432) = word c.a.q.heads.length := by
    rw [readView]
    exact val123
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 ok129 get129 ok131 get131
  let path : List (Fin 250) := [129, 130, 131, 132]
  have run : Located c.base t path ∧ trace t path = (freeArgsEvents c) ∧ (∀ o ∈ (freeArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      freeArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok129,get129,ok131,get131]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      freeArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok129,get129,ok131,get131]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      freeArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok129,get129,ok131,get131]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      freeArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok129,get129,ok131,get131] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      freeArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok129,get129,ok131,get131]


theorem checkRow (e : Boundary rights c s) (ix : Nat)
    (h : At c s t (c.base+700))
    (in4 : t.regs.r8 = x)
    (in5 : t.regs.r9 = (c.a.state+slot c.a.q ix))
    (in6 : t.regs.r10 = y)
    (fit135 : c.a.readWord ((c.a.state+slot c.a.q ix)))
    (val127 : (view t.mem).read64 ((c.a.state+slot c.a.q ix)) = v) :
    ∃ u, Segment rights c.base t (checkRowEvents c ix) u ∧ At c s u (c.base+710) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rcx = (v >>> 32) ∧
      u.regs.r8 = x ∧
      u.regs.r9 = (c.a.state+slot c.a.q ix) ∧
      u.regs.r10 = y ∧
      u.regs.r11 = v := by
  have image := loaded e h.frame
  have ok135 := (e.reads ((c.a.state+slot c.a.q ix)) (.inr (.inl fit135)))
  have get135 : peek t.mem ((c.a.state+slot c.a.q ix)) = v := by
    rw [readView]
    exact val127
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 in5 in6 ok135 get135
  let path : List (Fin 250) := [135, 136, 137]
  have run : Located c.base t path ∧ trace t path = (checkRowEvents c ix) ∧ (∀ o ∈ (checkRowEvents c ix), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok135,get135]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok135,get135]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok135,get135]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok135,get135] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok135,get135]


theorem advanceRow (e : Boundary rights c s)
    (h : At c s t (c.base+716))
    (in4 : t.regs.r8 = x)
    (in5 : t.regs.r9 = y)
    (in6 : t.regs.r10 = v) :
    ∃ u, Segment rights c.base t (advanceRowEvents c) u ∧ At c s u (c.base+728) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = (x + 1) ∧
      u.regs.r9 = (y + 96) ∧
      u.regs.r10 = (v - 1) := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 in5 in6
  let path : List (Fin 250) := [140, 141, 142]
  have run : Located c.base t path ∧ trace t path = (advanceRowEvents c) ∧ (∀ o ∈ (advanceRowEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6]


end Libp2p.RpcMsg.X86_64
