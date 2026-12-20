import Models.RpcMsgX86_64Events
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


theorem captureTopic (e : Boundary rights c s)
    (h : At c s t (c.base+282))
    (in4 : t.regs.r8 = x)
    (in7 : t.regs.r11 = y)
    (val53 : (view t.mem).read64 (c.frame+176) = v) :
    ∃ u, Segment rights c.base t (captureTopicEvents c) u ∧ At c s u (c.base+306) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+120) ((x + y))).write64 (c.frame+128) (v)) := by
  have image := loaded e h.frame
  have ok56 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m56 := poke t.mem (c.frame+120) ((x + y))
  have fr56 : Same c s m56 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image56 := loaded e fr56
  have ok57 := (e.reads (c.frame+176) (.inl ⟨176,by decide,by decide,by decide,rfl⟩))
  have get57 : peek m56 (c.frame+176) = v := by
    rw [readView]
    simp only [m56,writeView]
    rw [savedWord e _ (c.frame+120) (c.frame+176) _ ⟨120,by decide,by decide,by decide,rfl⟩ ⟨176,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val53
  have ok58 := (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m58 := poke m56 (c.frame+128) (v)
  have fr58 : Same c s m58 := Same.writeAt e fr56 (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m56,m58] at image in4 in7 ok56 image56 ok57 get57 ok58
  let path : List (Fin 250) := [55, 56, 57, 58]
  have run : Located c.base t path ∧ trace t path = (captureTopicEvents c) ∧ (∀ o ∈ (captureTopicEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m56,m58,
      h.ipAt,h.stack,h.live,image,in4,in7,ok56,image56,ok57,get57,ok58]
  let u := roll t path
  have raw : u.mem = m58 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m56,m58,
      h.ipAt,h.stack,h.live,image,in4,in7,ok56,image56,ok57,get57,ok58]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+120) ((x + y))).write64 (c.frame+128) (v)) := by
    rw [raw]
    simp only [m56,m58,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((x + y))) 128 (by decide) (by decide) (by decide) (v))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr58,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m56,m58,
      h.ipAt,h.stack,h.live,image,in4,in7,ok56,image56,ok57,get57,ok58]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m56,m58,
      h.ipAt,h.stack,h.live,image,in4,in7,ok56,image56,ok57,get57,ok58] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m56,m58,
      h.ipAt,h.stack,h.live,image,in4,in7,ok56,image56,ok57,get57,ok58]


theorem captureData (e : Boundary rights c s)
    (h : At c s t (c.base+327))
    (in4 : t.regs.r8 = x)
    (in7 : t.regs.r11 = y)
    (val61 : (view t.mem).read64 (c.frame+176) = v) :
    ∃ u, Segment rights c.base t (captureDataEvents c) u ∧ At c s u (c.base+348) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+72) ((x + y))).write64 (c.frame+80) (v)) := by
  have image := loaded e h.frame
  have ok65 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m65 := poke t.mem (c.frame+72) ((x + y))
  have fr65 : Same c s m65 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image65 := loaded e fr65
  have ok66 := (e.reads (c.frame+176) (.inl ⟨176,by decide,by decide,by decide,rfl⟩))
  have get66 : peek m65 (c.frame+176) = v := by
    rw [readView]
    simp only [m65,writeView]
    rw [savedWord e _ (c.frame+72) (c.frame+176) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨176,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val61
  have ok67 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m67 := poke m65 (c.frame+80) (v)
  have fr67 : Same c s m67 := Same.writeAt e fr65 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m65,m67] at image in4 in7 ok65 image65 ok66 get66 ok67
  let path : List (Fin 250) := [64, 65, 66, 67]
  have run : Located c.base t path ∧ trace t path = (captureDataEvents c) ∧ (∀ o ∈ (captureDataEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureDataEvents,m65,m67,
      h.ipAt,h.stack,h.live,image,in4,in7,ok65,image65,ok66,get66,ok67]
  let u := roll t path
  have raw : u.mem = m67 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureDataEvents,m65,m67,
      h.ipAt,h.stack,h.live,image,in4,in7,ok65,image65,ok66,get66,ok67]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+72) ((x + y))).write64 (c.frame+80) (v)) := by
    rw [raw]
    simp only [m65,m67,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) ((x + y))) 80 (by decide) (by decide) (by decide) (v))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr67,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureDataEvents,m65,m67,
      h.ipAt,h.stack,h.live,image,in4,in7,ok65,image65,ok66,get66,ok67]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureDataEvents,m65,m67,
      h.ipAt,h.stack,h.live,image,in4,in7,ok65,image65,ok66,get66,ok67] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureDataEvents,m65,m67,
      h.ipAt,h.stack,h.live,image,in4,in7,ok65,image65,ok66,get66,ok67]


theorem markSigning (e : Boundary rights c s)
    (h : At c s t (c.base+363)) :
    ∃ u, Segment rights c.base t (markSigningEvents c) u ∧ At c s u (c.base+375) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+88) ((1#64))) := by
  have image := loaded e h.frame
  have ok72 := (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m72 := poke t.mem (c.frame+88) ((1#64))
  have fr72 : Same c s m72 := Same.writeAt e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m72] at image ok72
  let path : List (Fin 250) := [71, 72]
  have run : Located c.base t path ∧ trace t path = (markSigningEvents c) ∧ (∀ o ∈ (markSigningEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markSigningEvents,m72,
      h.ipAt,h.stack,h.live,image,ok72]
  let u := roll t path
  have raw : u.mem = m72 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markSigningEvents,m72,
      h.ipAt,h.stack,h.live,image,ok72]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+88) ((1#64))) := by
    rw [raw]
    simp only [m72,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr72,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markSigningEvents,m72,
      h.ipAt,h.stack,h.live,image,ok72]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markSigningEvents,m72,
      h.ipAt,h.stack,h.live,image,ok72] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markSigningEvents,m72,
      h.ipAt,h.stack,h.live,image,ok72]


end Libp2p.RpcMsg.X86_64
