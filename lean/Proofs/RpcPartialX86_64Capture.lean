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


theorem advanceField (e : Boundary rights c s) (wire : Word)
    (h : At c s t (c.base+266))
    (val48 : (view t.mem).read64 (c.frame+56) = x)
    (val49 : (view t.mem).read64 (c.frame+64) = y)
    (val50 : (view t.mem).read64 (c.frame+184) = v)
    (val55 : (view t.mem).read64 (c.frame+160) = wire) :
    ∃ u, Segment rights c.base t (advanceFieldEvents c) u ∧ At c s u (c.base+308) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) ∧
      u.regs.r8 = x ∧
      u.regs.r9 = wire := by
  have image := loaded e h.frame
  have ok52 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get52 : peek t.mem (c.frame+56) = x := by
    rw [readView]
    exact val48
  have ok53 := (e.reads (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  have get53 : peek t.mem (c.frame+64) = y := by
    rw [readView]
    exact val49
  have ok54 := (e.reads (c.frame+184) (.inl ⟨184,by decide,by decide,by decide,rfl⟩))
  have get54 : peek t.mem (c.frame+184) = v := by
    rw [readView]
    exact val50
  have ok56 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m56 := poke t.mem (c.frame+64) ((y - v))
  have fr56 : Same c s m56 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image56 := loaded e fr56
  have ok58 := (e.writes (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  let m58 := poke m56 (c.frame+56) ((v + x))
  have fr58 : Same c s m58 := Same.writeAt e fr56 (.inl ⟨56,by decide,by decide,by decide,rfl⟩) _
  have image58 := loaded e fr58
  have ok59 := (e.reads (c.frame+160) (.inl ⟨160,by decide,by decide,by decide,rfl⟩))
  have get59 : peek m58 (c.frame+160) = wire := by
    rw [readView]
    simp only [m56,m58,writeView]
    rw [savedWord e _ (c.frame+56) (c.frame+160) _ ⟨56,by decide,by decide,by decide,rfl⟩ ⟨160,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]), savedWord e _ (c.frame+64) (c.frame+160) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨160,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val55
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m56,m58] at image ok52 get52 ok53 get53 ok54 get54 ok56 image56 ok58 image58 ok59 get59
  let path : List (Fin 205) := [52, 53, 54, 55, 56, 57, 58, 59]
  have run : Located c.base t path ∧ trace t path = (advanceFieldEvents c) ∧ (∀ o ∈ (advanceFieldEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m56,m58,
      h.ipAt,h.stack,h.live,image,ok52,get52,ok53,get53,ok54,get54,ok56,image56,ok58,image58,ok59,get59]
  let u := roll t path
  have raw : u.mem = m58 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m56,m58,
      h.ipAt,h.stack,h.live,image,ok52,get52,ok53,get53,ok54,get54,ok56,image56,ok58,image58,ok59,get59]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) := by
    rw [raw]
    simp only [m56,m58,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) ((y - v))) 56 (by decide) (by decide) (by decide) ((v + x)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr58,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m56,m58,
      h.ipAt,h.stack,h.live,image,ok52,get52,ok53,get53,ok54,get54,ok56,image56,ok58,image58,ok59,get59]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m56,m58,
      h.ipAt,h.stack,h.live,image,ok52,get52,ok53,get53,ok54,get54,ok56,image56,ok58,image58,ok59,get59] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m56,m58,
      h.ipAt,h.stack,h.live,image,ok52,get52,ok53,get53,ok54,get54,ok56,image56,ok58,image58,ok59,get59]


theorem bytesField (e : Boundary rights c s) (size : Word)
    (h : At c s t (c.base+318))
    (in4 : t.regs.r8 = x)
    (val57 : (view t.mem).read64 (c.frame+152) = y)
    (val58 : (view t.mem).read64 (c.frame+168) = v)
    (val60 : (view t.mem).read64 (c.frame+176) = size) :
    ∃ u, Segment rights c.base t (bytesFieldEvents c) u ∧ At c s u (c.base+345) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = (x + v) ∧
      u.regs.r9 = y ∧
      u.regs.r11 = size := by
  have image := loaded e h.frame
  have ok62 := (e.reads (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  have get62 : peek t.mem (c.frame+152) = y := by
    rw [readView]
    exact val57
  have ok63 := (e.reads (c.frame+168) (.inl ⟨168,by decide,by decide,by decide,rfl⟩))
  have get63 : peek t.mem (c.frame+168) = v := by
    rw [readView]
    exact val58
  have ok65 := (e.reads (c.frame+176) (.inl ⟨176,by decide,by decide,by decide,rfl⟩))
  have get65 : peek t.mem (c.frame+176) = size := by
    rw [readView]
    exact val60
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok62 get62 ok63 get63 ok65 get65
  let path : List (Fin 205) := [62, 63, 64, 65]
  have run : Located c.base t path ∧ trace t path = (bytesFieldEvents c) ∧ (∀ o ∈ (bytesFieldEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      bytesFieldEvents,
      h.ipAt,h.stack,h.live,image,in4,ok62,get62,ok63,get63,ok65,get65]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      bytesFieldEvents,
      h.ipAt,h.stack,h.live,image,in4,ok62,get62,ok63,get63,ok65,get65]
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
      bytesFieldEvents,
      h.ipAt,h.stack,h.live,image,in4,ok62,get62,ok63,get63,ok65,get65]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      bytesFieldEvents,
      h.ipAt,h.stack,h.live,image,in4,ok62,get62,ok63,get63,ok65,get65] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      bytesFieldEvents,
      h.ipAt,h.stack,h.live,image,in4,ok62,get62,ok63,get63,ok65,get65]


theorem captureMetadata (e : Boundary rights c s)
    (h : At c s t (c.base+373))
    (in4 : t.regs.r8 = x)
    (in7 : t.regs.r11 = y) :
    ∃ u, Segment rights c.base t (captureMetadataEvents c) u ∧ At c s u (c.base+383) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+104) (x)).write64 (c.frame+112) (y)) := by
  have image := loaded e h.frame
  have ok74 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m74 := poke t.mem (c.frame+104) (x)
  have fr74 : Same c s m74 := Same.writeAt e h.frame (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  have image74 := loaded e fr74
  have ok75 := (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m75 := poke m74 (c.frame+112) (y)
  have fr75 : Same c s m75 := Same.writeAt e fr74 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m74,m75] at image in4 in7 ok74 image74 ok75
  let path : List (Fin 205) := [74, 75]
  have run : Located c.base t path ∧ trace t path = (captureMetadataEvents c) ∧ (∀ o ∈ (captureMetadataEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureMetadataEvents,m74,m75,
      h.ipAt,h.stack,h.live,image,in4,in7,ok74,image74,ok75]
  let u := roll t path
  have raw : u.mem = m75 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureMetadataEvents,m74,m75,
      h.ipAt,h.stack,h.live,image,in4,in7,ok74,image74,ok75]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+104) (x)).write64 (c.frame+112) (y)) := by
    rw [raw]
    simp only [m74,m75,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) (x)) 112 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr75,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureMetadataEvents,m74,m75,
      h.ipAt,h.stack,h.live,image,in4,in7,ok74,image74,ok75]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureMetadataEvents,m74,m75,
      h.ipAt,h.stack,h.live,image,in4,in7,ok74,image74,ok75] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureMetadataEvents,m74,m75,
      h.ipAt,h.stack,h.live,image,in4,in7,ok74,image74,ok75]


theorem captureTopic (e : Boundary rights c s)
    (h : At c s t (c.base+388))
    (in4 : t.regs.r8 = x)
    (in7 : t.regs.r11 = y) :
    ∃ u, Segment rights c.base t (captureTopicEvents c) u ∧ At c s u (c.base+401) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+120) (x)).write64 (c.frame+128) (y)) := by
  have image := loaded e h.frame
  have ok77 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m77 := poke t.mem (c.frame+120) (x)
  have fr77 : Same c s m77 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image77 := loaded e fr77
  have ok78 := (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m78 := poke m77 (c.frame+128) (y)
  have fr78 : Same c s m78 := Same.writeAt e fr77 (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m77,m78] at image in4 in7 ok77 image77 ok78
  let path : List (Fin 205) := [77, 78]
  have run : Located c.base t path ∧ trace t path = (captureTopicEvents c) ∧ (∀ o ∈ (captureTopicEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m77,m78,
      h.ipAt,h.stack,h.live,image,in4,in7,ok77,image77,ok78]
  let u := roll t path
  have raw : u.mem = m78 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m77,m78,
      h.ipAt,h.stack,h.live,image,in4,in7,ok77,image77,ok78]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+120) (x)).write64 (c.frame+128) (y)) := by
    rw [raw]
    simp only [m77,m78,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) (x)) 128 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr78,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m77,m78,
      h.ipAt,h.stack,h.live,image,in4,in7,ok77,image77,ok78]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m77,m78,
      h.ipAt,h.stack,h.live,image,in4,in7,ok77,image77,ok78] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureTopicEvents,m77,m78,
      h.ipAt,h.stack,h.live,image,in4,in7,ok77,image77,ok78]


theorem captureGroup (e : Boundary rights c s)
    (h : At c s t (c.base+406))
    (in4 : t.regs.r8 = x)
    (in7 : t.regs.r11 = y) :
    ∃ u, Segment rights c.base t (captureGroupEvents c) u ∧ At c s u (c.base+416) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) := by
  have image := loaded e h.frame
  have ok80 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m80 := poke t.mem (c.frame+72) (x)
  have fr80 : Same c s m80 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image80 := loaded e fr80
  have ok81 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m81 := poke m80 (c.frame+80) (y)
  have fr81 : Same c s m81 := Same.writeAt e fr80 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m80,m81] at image in4 in7 ok80 image80 ok81
  let path : List (Fin 205) := [80, 81]
  have run : Located c.base t path ∧ trace t path = (captureGroupEvents c) ∧ (∀ o ∈ (captureGroupEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureGroupEvents,m80,m81,
      h.ipAt,h.stack,h.live,image,in4,in7,ok80,image80,ok81]
  let u := roll t path
  have raw : u.mem = m81 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureGroupEvents,m80,m81,
      h.ipAt,h.stack,h.live,image,in4,in7,ok80,image80,ok81]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) := by
    rw [raw]
    simp only [m80,m81,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (x)) 80 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr81,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureGroupEvents,m80,m81,
      h.ipAt,h.stack,h.live,image,in4,in7,ok80,image80,ok81]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureGroupEvents,m80,m81,
      h.ipAt,h.stack,h.live,image,in4,in7,ok80,image80,ok81] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureGroupEvents,m80,m81,
      h.ipAt,h.stack,h.live,image,in4,in7,ok80,image80,ok81]


theorem captureMessage (e : Boundary rights c s)
    (h : At c s t (c.base+421))
    (in4 : t.regs.r8 = x)
    (in7 : t.regs.r11 = y) :
    ∃ u, Segment rights c.base t (captureMessageEvents c) u ∧ At c s u (c.base+431) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+88) (x)).write64 (c.frame+96) (y)) := by
  have image := loaded e h.frame
  have ok83 := (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m83 := poke t.mem (c.frame+88) (x)
  have fr83 : Same c s m83 := Same.writeAt e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image83 := loaded e fr83
  have ok84 := (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m84 := poke m83 (c.frame+96) (y)
  have fr84 : Same c s m84 := Same.writeAt e fr83 (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m83,m84] at image in4 in7 ok83 image83 ok84
  let path : List (Fin 205) := [83, 84]
  have run : Located c.base t path ∧ trace t path = (captureMessageEvents c) ∧ (∀ o ∈ (captureMessageEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureMessageEvents,m83,m84,
      h.ipAt,h.stack,h.live,image,in4,in7,ok83,image83,ok84]
  let u := roll t path
  have raw : u.mem = m84 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureMessageEvents,m83,m84,
      h.ipAt,h.stack,h.live,image,in4,in7,ok83,image83,ok84]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+88) (x)).write64 (c.frame+96) (y)) := by
    rw [raw]
    simp only [m83,m84,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (x)) 96 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr84,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureMessageEvents,m83,m84,
      h.ipAt,h.stack,h.live,image,in4,in7,ok83,image83,ok84]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureMessageEvents,m83,m84,
      h.ipAt,h.stack,h.live,image,in4,in7,ok83,image83,ok84] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      captureMessageEvents,m83,m84,
      h.ipAt,h.stack,h.live,image,in4,in7,ok83,image83,ok84]


end Libp2p.RpcPartial.X86_64
