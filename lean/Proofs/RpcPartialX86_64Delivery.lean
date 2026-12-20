import Models.RpcPartialX86_64Events
import Proofs.RpcPartialX86_64Scratch

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem subscription (e : Boundary rights c s)
    (h : At c s t (c.base+605))
    (in4 : t.regs.r8 = x)
    (fit119 : c.a.readWord (c.a.input))
    (val110 : (view t.mem).read64 (c.a.input) = word c.a.q.peer)
    (fit120 : c.a.readWord (c.a.state+1352))
    (val111 : (view t.mem).read64 (c.a.state+1352) = word c.a.q.entries.length)
    (fit124 : c.a.readWord (c.a.state+1360))
    (val115 : (view t.mem).read64 (c.a.state+1360) = word c.a.q.subscriptions) :
    ∃ u, Segment rights c.base t (subscriptionEvents c) u ∧ At c s u (c.base+649) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = x ∧
      u.regs.r9 = (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state) := by
  have image := loaded e h.frame
  have ok117 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get117 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok118 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get118 : peek t.mem (c.frame+24) = c.a.input := by
    rw [readView]
    exact h.saved.input
  have ok119 := (e.reads (c.a.input) (.inr (.inl fit119)))
  have get119 : peek t.mem (c.a.input) = word c.a.q.peer := by
    rw [readView]
    exact val110
  have ok120 := (e.reads (c.a.state+1352) (.inr (.inl fit120)))
  have get120 : peek t.mem (c.a.state+1352) = word c.a.q.entries.length := by
    rw [readView]
    exact val111
  have ok124 := (e.reads (c.a.state+1360) (.inr (.inl fit124)))
  have get124 : peek t.mem (c.a.state+1360) = word c.a.q.subscriptions := by
    rw [readView]
    exact val115
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok117 get117 ok118 get118 ok119 get119 ok120 get120 ok124 get124
  let path : List (Fin 205) := [117, 118, 119, 120, 121, 122, 123, 124, 125, 126]
  have run : Located c.base t path ∧ trace t path = (subscriptionEvents c) ∧ (∀ o ∈ (subscriptionEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscriptionEvents,
      h.ipAt,h.stack,h.live,image,in4,ok117,get117,ok118,get118,ok119,get119,ok120,get120,ok124,get124]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscriptionEvents,
      h.ipAt,h.stack,h.live,image,in4,ok117,get117,ok118,get118,ok119,get119,ok120,get120,ok124,get124]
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
      subscriptionEvents,
      h.ipAt,h.stack,h.live,image,in4,ok117,get117,ok118,get118,ok119,get119,ok120,get120,ok124,get124]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscriptionEvents,
      h.ipAt,h.stack,h.live,image,in4,ok117,get117,ok118,get118,ok119,get119,ok120,get120,ok124,get124] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscriptionEvents,
      h.ipAt,h.stack,h.live,image,in4,ok117,get117,ok118,get118,ok119,get119,ok120,get120,ok124,get124]


theorem saveFlags (e : Boundary rights c s) (ix : Nat)
    (h : At c s t (c.base+649))
    (in0 : t.regs.rdi = c.a.state)
    (in4 : t.regs.r8 = word ix)
    (in5 : t.regs.r9 = (c.a.sub ix))
    (fit127 : c.a.readWord ((c.a.sub ix)))
    (val118 : (view t.mem).read64 ((c.a.sub ix)) = c.a.q.peerFlags ix) :
    ∃ u, Segment rights c.base t (saveFlagsEvents c ix) u ∧ At c s u (c.base+668) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+136) (((c.a.q.peerFlags ix >>> 3) &&& 3))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = word ix := by
  have image := loaded e h.frame
  have ok127 := (e.reads ((c.a.sub ix)) (.inr (.inl fit127)))
  have get127 : peek t.mem ((c.a.sub ix)) = c.a.q.peerFlags ix := by
    rw [readView]
    exact val118
  have ok130 := (e.writes (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  let m130 := poke t.mem (c.frame+136) (((c.a.q.peerFlags ix >>> 3) &&& 3))
  have fr130 : Same c s m130 := Same.writeAt e h.frame (.inl ⟨136,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m130] at image in0 in4 in5 ok127 get127 ok130
  let path : List (Fin 205) := [127, 128, 129, 130]
  have run : Located c.base t path ∧ trace t path = (saveFlagsEvents c ix) ∧ (∀ o ∈ (saveFlagsEvents c ix), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveFlagsEvents,m130,
      h.ipAt,h.stack,h.live,image,in0,in4,in5,ok127,get127,ok130]
  let u := roll t path
  have raw : u.mem = m130 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveFlagsEvents,m130,
      h.ipAt,h.stack,h.live,image,in0,in4,in5,ok127,get127,ok130]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+136) (((c.a.q.peerFlags ix >>> 3) &&& 3))) := by
    rw [raw]
    simp only [m130,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 136 (by decide) (by decide) (by decide) (((c.a.q.peerFlags ix >>> 3) &&& 3)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr130,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveFlagsEvents,m130,
      h.ipAt,h.stack,h.live,image,in0,in4,in5,ok127,get127,ok130]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveFlagsEvents,m130,
      h.ipAt,h.stack,h.live,image,in0,in4,in5,ok127,get127,ok130] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveFlagsEvents,m130,
      h.ipAt,h.stack,h.live,image,in0,in4,in5,ok127,get127,ok130]


theorem topicRow (e : Boundary rights c s)
    (h : At c s t (c.base+668))
    (in0 : t.regs.rdi = c.a.state)
    (in4 : t.regs.r8 = x)
    (fit133 : c.a.readWord (c.a.state+1344))
    (val124 : (view t.mem).read64 (c.a.state+1344) = word c.a.q.table) :
    ∃ u, Segment rights c.base t (topicRowEvents c) u ∧ At c s u (c.base+692) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = (((x * (456#64)) + word c.a.q.table) + c.a.state) := by
  have image := loaded e h.frame
  have ok133 := (e.reads (c.a.state+1344) (.inr (.inl fit133)))
  have get133 : peek t.mem (c.a.state+1344) = word c.a.q.table := by
    rw [readView]
    exact val124
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in4 ok133 get133
  let path : List (Fin 205) := [131, 132, 133, 134, 135]
  have run : Located c.base t path ∧ trace t path = (topicRowEvents c) ∧ (∀ o ∈ (topicRowEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicRowEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok133,get133]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicRowEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok133,get133]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicRowEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok133,get133]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicRowEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok133,get133] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicRowEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok133,get133]


theorem topicMask (e : Boundary rights c s) (ix : Nat)
    (h : At c s t (c.base+692))
    (in4 : t.regs.r8 = (c.a.topic ix))
    (fit136 : c.a.readWord ((c.a.topic ix)+8))
    (val127 : (view t.mem).read64 ((c.a.topic ix)+8) = c.a.q.topicFlags ix) :
    ∃ u, Segment rights c.base t (topicMaskEvents c ix) u ∧ At c s u (c.base+700) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r9 = (c.a.q.topicFlags ix &&& 4) := by
  have image := loaded e h.frame
  have ok136 := (e.reads ((c.a.topic ix)+8) (.inr (.inl fit136)))
  have get136 : peek t.mem ((c.a.topic ix)+8) = c.a.q.topicFlags ix := by
    rw [readView]
    exact val127
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok136 get136
  let path : List (Fin 205) := [136, 137]
  have run : Located c.base t path ∧ trace t path = (topicMaskEvents c ix) ∧ (∀ o ∈ (topicMaskEvents c ix), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicMaskEvents,
      h.ipAt,h.stack,h.live,image,in4,ok136,get136]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicMaskEvents,
      h.ipAt,h.stack,h.live,image,in4,ok136,get136]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicMaskEvents,
      h.ipAt,h.stack,h.live,image,in4,ok136,get136]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicMaskEvents,
      h.ipAt,h.stack,h.live,image,in4,ok136,get136] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicMaskEvents,
      h.ipAt,h.stack,h.live,image,in4,ok136,get136]


theorem discard (e : Boundary rights c s)
    (h : At c s t (c.base+706)) :
    ∃ u, Segment rights c.base t (discardEvents c) u ∧ At c s u (c.base+718) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+96) ((0#64))) := by
  have image := loaded e h.frame
  have ok141 := (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m141 := poke t.mem (c.frame+96) ((0#64))
  have fr141 : Same c s m141 := Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m141] at image ok141
  let path : List (Fin 205) := [140, 141]
  have run : Located c.base t path ∧ trace t path = (discardEvents c) ∧ (∀ o ∈ (discardEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      discardEvents,m141,
      h.ipAt,h.stack,h.live,image,ok141]
  let u := roll t path
  have raw : u.mem = m141 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      discardEvents,m141,
      h.ipAt,h.stack,h.live,image,ok141]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+96) ((0#64))) := by
    rw [raw]
    simp only [m141,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr141,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      discardEvents,m141,
      h.ipAt,h.stack,h.live,image,ok141]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      discardEvents,m141,
      h.ipAt,h.stack,h.live,image,ok141] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      discardEvents,m141,
      h.ipAt,h.stack,h.live,image,ok141]


theorem remaining (e : Boundary rights c s)
    (h : At c s t (c.base+718))
    (val134 : (view t.mem).read64 (c.frame+112) = x)
    (val135 : (view t.mem).read64 (c.frame+96) = y) :
    ∃ u, Segment rights c.base t (remainingEvents c) u ∧ At c s u (c.base+731) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = (x ||| y) := by
  have image := loaded e h.frame
  have ok142 := (e.reads (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  have get142 : peek t.mem (c.frame+112) = x := by
    rw [readView]
    exact val134
  have ok143 := (e.reads (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  have get143 : peek t.mem (c.frame+96) = y := by
    rw [readView]
    exact val135
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok142 get142 ok143 get143
  let path : List (Fin 205) := [142, 143, 144]
  have run : Located c.base t path ∧ trace t path = (remainingEvents c) ∧ (∀ o ∈ (remainingEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      remainingEvents,
      h.ipAt,h.stack,h.live,image,ok142,get142,ok143,get143]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      remainingEvents,
      h.ipAt,h.stack,h.live,image,ok142,get142,ok143,get143]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      remainingEvents,
      h.ipAt,h.stack,h.live,image,ok142,get142,ok143,get143]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      remainingEvents,
      h.ipAt,h.stack,h.live,image,ok142,get142,ok143,get143] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      remainingEvents,
      h.ipAt,h.stack,h.live,image,ok142,get142,ok143,get143]


end Libp2p.RpcPartial.X86_64
