import Models.RpcSubX86_64Events
import Proofs.RpcSubX86_64Scratch

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem subscription (e : Boundary rights c s)
    (h : At c s t (c.base+641))
    (in4 : t.regs.r8 = x)
    (fit128 : c.a.readWord (c.a.input))
    (val119 : (view t.mem).read64 (c.a.input) = word c.a.q.peer)
    (fit129 : c.a.readWord (c.a.state+1352))
    (val120 : (view t.mem).read64 (c.a.state+1352) = word c.a.q.entries.length)
    (fit133 : c.a.readWord (c.a.state+1360))
    (val124 : (view t.mem).read64 (c.a.state+1360) = word c.a.q.subscriptions) :
    ∃ u, Segment rights c.base t (subscriptionEvents c) u ∧ At c s u (c.base+690) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+96) ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = x ∧
      u.regs.r9 = (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state) := by
  have image := loaded e h.frame
  have ok126 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get126 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok127 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get127 : peek t.mem (c.frame+24) = c.a.input := by
    rw [readView]
    exact h.saved.input
  have ok128 := (e.reads (c.a.input) (.inr (.inl fit128)))
  have get128 : peek t.mem (c.a.input) = word c.a.q.peer := by
    rw [readView]
    exact val119
  have ok129 := (e.reads (c.a.state+1352) (.inr (.inl fit129)))
  have get129 : peek t.mem (c.a.state+1352) = word c.a.q.entries.length := by
    rw [readView]
    exact val120
  have ok133 := (e.reads (c.a.state+1360) (.inr (.inl fit133)))
  have get133 : peek t.mem (c.a.state+1360) = word c.a.q.subscriptions := by
    rw [readView]
    exact val124
  have ok136 := (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m136 := poke t.mem (c.frame+96) ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state))
  have fr136 : Same c s m136 := Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m136] at image in4 ok126 get126 ok127 get127 ok128 get128 ok129 get129 ok133 get133 ok136
  let path : List (Fin 239) := [126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136]
  have run : Located c.base t path ∧ trace t path = (subscriptionEvents c) ∧ (∀ o ∈ (subscriptionEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscriptionEvents,m136,
      h.ipAt,h.stack,h.live,image,in4,ok126,get126,ok127,get127,ok128,get128,ok129,get129,ok133,get133,ok136]
  let u := roll t path
  have raw : u.mem = m136 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscriptionEvents,m136,
      h.ipAt,h.stack,h.live,image,in4,ok126,get126,ok127,get127,ok128,get128,ok129,get129,ok133,get133,ok136]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+96) ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state))) := by
    rw [raw]
    simp only [m136,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr136,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscriptionEvents,m136,
      h.ipAt,h.stack,h.live,image,in4,ok126,get126,ok127,get127,ok128,get128,ok129,get129,ok133,get133,ok136]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscriptionEvents,m136,
      h.ipAt,h.stack,h.live,image,in4,ok126,get126,ok127,get127,ok128,get128,ok129,get129,ok133,get133,ok136] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscriptionEvents,m136,
      h.ipAt,h.stack,h.live,image,in4,ok126,get126,ok127,get127,ok128,get128,ok129,get129,ok133,get133,ok136]


theorem topicRow (e : Boundary rights c s)
    (h : At c s t (c.base+690))
    (in0 : t.regs.rdi = c.a.state)
    (in4 : t.regs.r8 = x)
    (in5 : t.regs.r9 = y)
    (fit139 : c.a.readWord (c.a.state+1344))
    (val130 : (view t.mem).read64 (c.a.state+1344) = word c.a.q.table) :
    ∃ u, Segment rights c.base t (topicRowEvents c) u ∧ At c s u (c.base+719) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+104) ((((x * (456#64)) + word c.a.q.table) + c.a.state))) ∧
      u.regs.r9 = y := by
  have image := loaded e h.frame
  have ok139 := (e.reads (c.a.state+1344) (.inr (.inl fit139)))
  have get139 : peek t.mem (c.a.state+1344) = word c.a.q.table := by
    rw [readView]
    exact val130
  have ok142 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m142 := poke t.mem (c.frame+104) ((((x * (456#64)) + word c.a.q.table) + c.a.state))
  have fr142 : Same c s m142 := Same.writeAt e h.frame (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m142] at image in0 in4 in5 ok139 get139 ok142
  let path : List (Fin 239) := [137, 138, 139, 140, 141, 142]
  have run : Located c.base t path ∧ trace t path = (topicRowEvents c) ∧ (∀ o ∈ (topicRowEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicRowEvents,m142,
      h.ipAt,h.stack,h.live,image,in0,in4,in5,ok139,get139,ok142]
  let u := roll t path
  have raw : u.mem = m142 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicRowEvents,m142,
      h.ipAt,h.stack,h.live,image,in0,in4,in5,ok139,get139,ok142]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+104) ((((x * (456#64)) + word c.a.q.table) + c.a.state))) := by
    rw [raw]
    simp only [m142,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) ((((x * (456#64)) + word c.a.q.table) + c.a.state)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr142,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicRowEvents,m142,
      h.ipAt,h.stack,h.live,image,in0,in4,in5,ok139,get139,ok142]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicRowEvents,m142,
      h.ipAt,h.stack,h.live,image,in0,in4,in5,ok139,get139,ok142] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      topicRowEvents,m142,
      h.ipAt,h.stack,h.live,image,in0,in4,in5,ok139,get139,ok142]


theorem subscribed (e : Boundary rights c s) (ix : Nat)
    (h : At c s t (c.base+719))
    (in5 : t.regs.r9 = (c.a.sub ix))
    (fit143 : c.a.readWord ((c.a.sub ix)))
    (val134 : (view t.mem).read64 ((c.a.sub ix)) = member c.a.q ix)
    (val136 : (view t.mem).read64 (c.frame+72) = x) :
    ∃ u, Segment rights c.base t (subscribedEvents c ix) u ∧ At c s u (c.base+731) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r10 = (member c.a.q ix &&& 1) ∧
      u.regs.r11 = x := by
  have image := loaded e h.frame
  have ok143 := (e.reads ((c.a.sub ix)) (.inr (.inl fit143)))
  have get143 : peek t.mem ((c.a.sub ix)) = member c.a.q ix := by
    rw [readView]
    exact val134
  have ok145 := (e.reads (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  have get145 : peek t.mem (c.frame+72) = x := by
    rw [readView]
    exact val136
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in5 ok143 get143 ok145 get145
  let path : List (Fin 239) := [143, 144, 145]
  have run : Located c.base t path ∧ trace t path = (subscribedEvents c ix) ∧ (∀ o ∈ (subscribedEvents c ix), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscribedEvents,
      h.ipAt,h.stack,h.live,image,in5,ok143,get143,ok145,get145]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscribedEvents,
      h.ipAt,h.stack,h.live,image,in5,ok143,get143,ok145,get145]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscribedEvents,
      h.ipAt,h.stack,h.live,image,in5,ok143,get143,ok145,get145]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscribedEvents,
      h.ipAt,h.stack,h.live,image,in5,ok143,get143,ok145,get145] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      subscribedEvents,
      h.ipAt,h.stack,h.live,image,in5,ok143,get143,ok145,get145]


theorem notifyArgs (e : Boundary rights c s)
    (h : At c s t (c.base+751))
    (in7 : t.regs.r11 = x) :
    ∃ u, Segment rights c.base t (notifyArgsEvents c) u ∧ At c s u (c.base+774) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+56) (x)) ∧
      u.regs.rdi = c.a.actions ∧
      u.regs.rsi = c.frame+176 ∧
      u.regs.rdx = c.frame+48 := by
  have image := loaded e h.frame
  have ok151 := (e.writes (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  let m151 := poke t.mem (c.frame+56) (x)
  have fr151 : Same c s m151 := Same.writeAt e h.frame (.inl ⟨56,by decide,by decide,by decide,rfl⟩) _
  have image151 := loaded e fr151
  have ok152 := (e.reads (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have get152 : peek m151 (c.frame+32) = c.a.actions := by
    rw [readView]
    simp only [m151,writeView]
    rw [savedWord e _ (c.frame+56) (c.frame+32) _ ⟨56,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.actions
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m151] at image in7 ok151 image151 ok152 get152
  let path : List (Fin 239) := [151, 152, 153, 154]
  have run : Located c.base t path ∧ trace t path = (notifyArgsEvents c) ∧ (∀ o ∈ (notifyArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      notifyArgsEvents,m151,
      h.ipAt,h.stack,h.live,image,in7,ok151,image151,ok152,get152]
  let u := roll t path
  have raw : u.mem = m151 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      notifyArgsEvents,m151,
      h.ipAt,h.stack,h.live,image,in7,ok151,image151,ok152,get152]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+56) (x)) := by
    rw [raw]
    simp only [m151,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 56 (by decide) (by decide) (by decide) (x))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr151,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      notifyArgsEvents,m151,
      h.ipAt,h.stack,h.live,image,in7,ok151,image151,ok152,get152]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      notifyArgsEvents,m151,
      h.ipAt,h.stack,h.live,image,in7,ok151,image151,ok152,get152] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      notifyArgsEvents,m151,
      h.ipAt,h.stack,h.live,image,in7,ok151,image151,ok152,get152]


end Libp2p.RpcSub.X86_64
