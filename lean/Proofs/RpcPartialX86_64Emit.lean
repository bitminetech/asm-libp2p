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


theorem metadataOffset (e : Boundary rights c s)
    (h : At c s t (c.base+904))
    (in4 : t.regs.r8 = c.a.dest)
    (val167 : (view t.mem).read64 (c.frame+104) = x)
    (fit179 : c.a.editWord (c.a.dest+56)) :
    ∃ u, Segment rights c.base t (metadataOffsetEvents c) u ∧ At c s u (c.base+913) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.dest+56) (x)) ∧
      u.regs.r8 = c.a.dest ∧
      u.regs.r11 = x := by
  have image := loaded e h.frame
  have ok178 := (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get178 : peek t.mem (c.frame+104) = x := by
    rw [readView]
    exact val167
  have ok179 := (e.writes (c.a.dest+56) (.inr fit179))
  let m179 := poke t.mem (c.a.dest+56) (x)
  have fr179 : Same c s m179 := Same.writeAt e h.frame (.inr fit179) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m179] at image in4 ok178 get178 ok179
  let path : List (Fin 205) := [178, 179]
  have run : Located c.base t path ∧ trace t path = (metadataOffsetEvents c) ∧ (∀ o ∈ (metadataOffsetEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      metadataOffsetEvents,m179,
      h.ipAt,h.stack,h.live,image,in4,ok178,get178,ok179]
  let u := roll t path
  have raw : u.mem = m179 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      metadataOffsetEvents,m179,
      h.ipAt,h.stack,h.live,image,in4,ok178,get178,ok179]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.dest+56) (x)) := by
    rw [raw]
    simp only [m179,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit179 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr179,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      metadataOffsetEvents,m179,
      h.ipAt,h.stack,h.live,image,in4,ok178,get178,ok179]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      metadataOffsetEvents,m179,
      h.ipAt,h.stack,h.live,image,in4,ok178,get178,ok179] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      metadataOffsetEvents,m179,
      h.ipAt,h.stack,h.live,image,in4,ok178,get178,ok179]


theorem messageSize (e : Boundary rights c s)
    (h : At c s t (c.base+913))
    (in4 : t.regs.r8 = c.a.dest)
    (val170 : (view t.mem).read64 (c.frame+96) = x)
    (fit181 : c.a.editWord (c.a.dest+80)) :
    ∃ u, Segment rights c.base t (messageSizeEvents c) u ∧ At c s u (c.base+922) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.dest+80) (x)) ∧
      u.regs.r8 = c.a.dest ∧
      u.regs.r10 = x := by
  have image := loaded e h.frame
  have ok180 := (e.reads (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  have get180 : peek t.mem (c.frame+96) = x := by
    rw [readView]
    exact val170
  have ok181 := (e.writes (c.a.dest+80) (.inr fit181))
  let m181 := poke t.mem (c.a.dest+80) (x)
  have fr181 : Same c s m181 := Same.writeAt e h.frame (.inr fit181) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m181] at image in4 ok180 get180 ok181
  let path : List (Fin 205) := [180, 181]
  have run : Located c.base t path ∧ trace t path = (messageSizeEvents c) ∧ (∀ o ∈ (messageSizeEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      messageSizeEvents,m181,
      h.ipAt,h.stack,h.live,image,in4,ok180,get180,ok181]
  let u := roll t path
  have raw : u.mem = m181 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      messageSizeEvents,m181,
      h.ipAt,h.stack,h.live,image,in4,ok180,get180,ok181]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.dest+80) (x)) := by
    rw [raw]
    simp only [m181,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+80) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit181 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr181,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      messageSizeEvents,m181,
      h.ipAt,h.stack,h.live,image,in4,ok180,get180,ok181]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      messageSizeEvents,m181,
      h.ipAt,h.stack,h.live,image,in4,ok180,get180,ok181] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      messageSizeEvents,m181,
      h.ipAt,h.stack,h.live,image,in4,ok180,get180,ok181]


theorem messageOffset (e : Boundary rights c s)
    (h : At c s t (c.base+928))
    (in4 : t.regs.r8 = c.a.dest)
    (val173 : (view t.mem).read64 (c.frame+88) = x)
    (fit185 : c.a.editWord (c.a.dest+72)) :
    ∃ u, Segment rights c.base t (messageOffsetEvents c) u ∧ At c s u (c.base+937) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.dest+72) (x)) ∧
      u.regs.r8 = c.a.dest ∧
      u.regs.r11 = x := by
  have image := loaded e h.frame
  have ok184 := (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get184 : peek t.mem (c.frame+88) = x := by
    rw [readView]
    exact val173
  have ok185 := (e.writes (c.a.dest+72) (.inr fit185))
  let m185 := poke t.mem (c.a.dest+72) (x)
  have fr185 : Same c s m185 := Same.writeAt e h.frame (.inr fit185) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m185] at image in4 ok184 get184 ok185
  let path : List (Fin 205) := [184, 185]
  have run : Located c.base t path ∧ trace t path = (messageOffsetEvents c) ∧ (∀ o ∈ (messageOffsetEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      messageOffsetEvents,m185,
      h.ipAt,h.stack,h.live,image,in4,ok184,get184,ok185]
  let u := roll t path
  have raw : u.mem = m185 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      messageOffsetEvents,m185,
      h.ipAt,h.stack,h.live,image,in4,ok184,get184,ok185]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.dest+72) (x)) := by
    rw [raw]
    simp only [m185,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit185 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr185,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      messageOffsetEvents,m185,
      h.ipAt,h.stack,h.live,image,in4,ok184,get184,ok185]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      messageOffsetEvents,m185,
      h.ipAt,h.stack,h.live,image,in4,ok184,get184,ok185] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      messageOffsetEvents,m185,
      h.ipAt,h.stack,h.live,image,in4,ok184,get184,ok185]


theorem startName (e : Boundary rights c s)
    (h : At c s t (c.base+937))
    (in4 : t.regs.r8 = c.a.dest)
    (val179 : (view t.mem).read64 (c.frame+128) = x) :
    ∃ u, Segment rights c.base t (startNameEvents c) u ∧ At c s u (c.base+960) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = c.frame+208 ∧
      u.regs.r9 = (c.a.dest + 88) ∧
      u.regs.r10 = x := by
  have image := loaded e h.frame
  have ok189 := (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get189 : peek t.mem (c.frame+128) = x := by
    rw [readView]
    exact val179
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok189 get189
  let path : List (Fin 205) := [186, 187, 188, 189]
  have run : Located c.base t path ∧ trace t path = (startNameEvents c) ∧ (∀ o ∈ (startNameEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startNameEvents,
      h.ipAt,h.stack,h.live,image,in4,ok189,get189]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startNameEvents,
      h.ipAt,h.stack,h.live,image,in4,ok189,get189]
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
      startNameEvents,
      h.ipAt,h.stack,h.live,image,in4,ok189,get189]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startNameEvents,
      h.ipAt,h.stack,h.live,image,in4,ok189,get189] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startNameEvents,
      h.ipAt,h.stack,h.live,image,in4,ok189,get189]


theorem one (e : Boundary rights c s)
    (h : At c s t (c.base+985)) :
    ∃ u, Segment rights c.base t (oneEvents c) u ∧ At c s u (c.base+992) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r10 = (1#64) := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image
  let path : List (Fin 205) := [197]
  have run : Located c.base t path ∧ trace t path = (oneEvents c) ∧ (∀ o ∈ (oneEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      oneEvents,
      h.ipAt,h.stack,h.live,image]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      oneEvents,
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
      oneEvents,
      h.ipAt,h.stack,h.live,image]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      oneEvents,
      h.ipAt,h.stack,h.live,image] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      oneEvents,
      h.ipAt,h.stack,h.live,image]


theorem zeroResult (e : Boundary rights c s)
    (h : At c s t (c.base+994)) :
    ∃ u, Segment rights c.base t (zeroResultEvents c) u ∧ At c s u (c.base+1001) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r10 = (0#64) := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image
  let path : List (Fin 205) := [199]
  have run : Located c.base t path ∧ trace t path = (zeroResultEvents c) ∧ (∀ o ∈ (zeroResultEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      zeroResultEvents,
      h.ipAt,h.stack,h.live,image]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      zeroResultEvents,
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
      zeroResultEvents,
      h.ipAt,h.stack,h.live,image]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      zeroResultEvents,
      h.ipAt,h.stack,h.live,image] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      zeroResultEvents,
      h.ipAt,h.stack,h.live,image]


end Libp2p.RpcPartial.X86_64
