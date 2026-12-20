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


theorem captureTopic (e : Boundary rights c s)
    (h : At c s t (c.base+277))
    (in4 : t.regs.r8 = x)
    (in7 : t.regs.r11 = y)
    (val52 : (view t.mem).read64 (c.frame+176) = v) :
    ∃ u, Segment rights c.base t (captureTopicEvents c) u ∧ At c s u (c.base+301) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+120) ((x + y))).write64 (c.frame+128) (v)) := by
  have image := loaded e h.frame
  have ok55 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m55 := poke t.mem (c.frame+120) ((x + y))
  have fr55 : Same c s m55 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image55 := loaded e fr55
  have ok56 := (e.reads (c.frame+176) (.inl ⟨176,by decide,by decide,by decide,rfl⟩))
  have get56 : peek m55 (c.frame+176) = v := by
    rw [readView]
    simp only [m55,writeView]
    rw [savedWord e _ (c.frame+120) (c.frame+176) _ ⟨120,by decide,by decide,by decide,rfl⟩ ⟨176,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val52
  have ok57 := (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m57 := poke m55 (c.frame+128) (v)
  have fr57 : Same c s m57 := Same.writeAt e fr55 (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m55,m57] at image in4 in7 ok55 image55 ok56 get56 ok57
  let path : List (Fin 239) := [54, 55, 56, 57]
  have run : Located c.base t path ∧ trace t path = (captureTopicEvents c) ∧ (∀ o ∈ (captureTopicEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m55,m57,
      h.ipAt,h.stack,h.live,image,in4,in7,ok55,image55,ok56,get56,ok57]
  let u := roll t path
  have raw : u.mem = m57 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m55,m57,
      h.ipAt,h.stack,h.live,image,in4,in7,ok55,image55,ok56,get56,ok57]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+120) ((x + y))).write64 (c.frame+128) (v)) := by
    rw [raw]
    simp only [m55,m57,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((x + y))) 128 (by decide) (by decide) (by decide) (v))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr57,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m55,m57,
      h.ipAt,h.stack,h.live,image,in4,in7,ok55,image55,ok56,get56,ok57]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m55,m57,
      h.ipAt,h.stack,h.live,image,in4,in7,ok55,image55,ok56,get56,ok57] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m55,m57,
      h.ipAt,h.stack,h.live,image,in4,in7,ok55,image55,ok56,get56,ok57]


theorem setTrue (e : Boundary rights c s)
    (h : At c s t (c.base+328)) :
    ∃ u, Segment rights c.base t (setTrueEvents c) u ∧ At c s u (c.base+335) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r11 = (1#64) := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image
  let path : List (Fin 239) := [65]
  have run : Located c.base t path ∧ trace t path = (setTrueEvents c) ∧ (∀ o ∈ (setTrueEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setTrueEvents,
      h.ipAt,h.stack,h.live,image]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setTrueEvents,
      h.ipAt,h.stack,h.live,image]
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
      setTrueEvents,
      h.ipAt,h.stack,h.live,image]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setTrueEvents,
      h.ipAt,h.stack,h.live,image] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setTrueEvents,
      h.ipAt,h.stack,h.live,image]


theorem captureSub (e : Boundary rights c s)
    (h : At c s t (c.base+335))
    (in7 : t.regs.r11 = x) :
    ∃ u, Segment rights c.base t (captureSubEvents c) u ∧ At c s u (c.base+340) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+72) (x)) := by
  have image := loaded e h.frame
  have ok66 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m66 := poke t.mem (c.frame+72) (x)
  have fr66 : Same c s m66 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m66] at image in7 ok66
  let path : List (Fin 239) := [66]
  have run : Located c.base t path ∧ trace t path = (captureSubEvents c) ∧ (∀ o ∈ (captureSubEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureSubEvents,m66,
      h.ipAt,h.stack,h.live,image,in7,ok66]
  let u := roll t path
  have raw : u.mem = m66 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureSubEvents,m66,
      h.ipAt,h.stack,h.live,image,in7,ok66]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+72) (x)) := by
    rw [raw]
    simp only [m66,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (x))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr66,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureSubEvents,m66,
      h.ipAt,h.stack,h.live,image,in7,ok66]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureSubEvents,m66,
      h.ipAt,h.stack,h.live,image,in7,ok66] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureSubEvents,m66,
      h.ipAt,h.stack,h.live,image,in7,ok66]


theorem captureRequest (e : Boundary rights c s)
    (h : At c s t (c.base+361)) :
    ∃ u, Segment rights c.base t (captureRequestEvents c) u ∧ At c s u (c.base+373) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+80) ((24#64))) := by
  have image := loaded e h.frame
  have ok73 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m73 := poke t.mem (c.frame+80) ((24#64))
  have fr73 : Same c s m73 := Same.writeAt e h.frame (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m73] at image ok73
  let path : List (Fin 239) := [72, 73]
  have run : Located c.base t path ∧ trace t path = (captureRequestEvents c) ∧ (∀ o ∈ (captureRequestEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureRequestEvents,m73,
      h.ipAt,h.stack,h.live,image,ok73]
  let u := roll t path
  have raw : u.mem = m73 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureRequestEvents,m73,
      h.ipAt,h.stack,h.live,image,ok73]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+80) ((24#64))) := by
    rw [raw]
    simp only [m73,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 80 (by decide) (by decide) (by decide) ((24#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr73,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureRequestEvents,m73,
      h.ipAt,h.stack,h.live,image,ok73]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureRequestEvents,m73,
      h.ipAt,h.stack,h.live,image,ok73] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureRequestEvents,m73,
      h.ipAt,h.stack,h.live,image,ok73]


theorem captureSupport (e : Boundary rights c s)
    (h : At c s t (c.base+388))
    (val71 : (view t.mem).read64 (c.frame+80) = x) :
    ∃ u, Segment rights c.base t (captureSupportEvents c) u ∧ At c s u (c.base+402) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+80) ((x ||| 16))) := by
  have image := loaded e h.frame
  have ok77 := (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get77 : peek t.mem (c.frame+80) = x := by
    rw [readView]
    exact val71
  have ok79 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m79 := poke t.mem (c.frame+80) ((x ||| 16))
  have fr79 : Same c s m79 := Same.writeAt e h.frame (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m79] at image ok77 get77 ok79
  let path : List (Fin 239) := [77, 78, 79]
  have run : Located c.base t path ∧ trace t path = (captureSupportEvents c) ∧ (∀ o ∈ (captureSupportEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureSupportEvents,m79,
      h.ipAt,h.stack,h.live,image,ok77,get77,ok79]
  let u := roll t path
  have raw : u.mem = m79 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureSupportEvents,m79,
      h.ipAt,h.stack,h.live,image,ok77,get77,ok79]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+80) ((x ||| 16))) := by
    rw [raw]
    simp only [m79,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 80 (by decide) (by decide) (by decide) ((x ||| 16)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr79,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureSupportEvents,m79,
      h.ipAt,h.stack,h.live,image,ok77,get77,ok79]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureSupportEvents,m79,
      h.ipAt,h.stack,h.live,image,ok77,get77,ok79] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureSupportEvents,m79,
      h.ipAt,h.stack,h.live,image,ok77,get77,ok79]


end Libp2p.RpcSub.X86_64
