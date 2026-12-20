import Models.MplexFrameX86_64Events
import Proofs.MplexFrameX86_64Scratch

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem getMatch (e : Boundary rights c s)
    (h : At c s t (c.base+186))
    (val34 : (view t.mem).read64 (c.a.input+8) = c.a.q.header)
    (val36 : (view t.mem).read64 (c.frame+88) = x) :
    ∃ u, Segment rights c.base t (getMatchEvents c) u ∧ At c s u (c.base+204) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x ∧
      u.regs.r9 = (c.a.q.header &&& 7) := by
  have image := loaded e h.frame
  have ok37 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get37 : peek t.mem (c.frame+56) = c.a.input := by
    rw [readView]
    exact h.saved.input
  have ok38 := (e.reads (c.a.input+8) (.inr (.inl .header)))
  have get38 : peek t.mem (c.a.input+8) = c.a.q.header := by
    rw [readView]
    exact val34
  have ok40 := (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get40 : peek t.mem (c.frame+88) = x := by
    rw [readView]
    exact val36
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok37 get37 ok38 get38 ok40 get40
  let path : List (Fin 194) := [37, 38, 39, 40]
  have run : Located c.base t path ∧ trace t path = (getMatchEvents c) ∧ (∀ o ∈ (getMatchEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getMatchEvents,
      h.ipAt,h.stack,h.live,image,ok37,get37,ok38,get38,ok40,get40]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getMatchEvents,
      h.ipAt,h.stack,h.live,image,ok37,get37,ok38,get38,ok40,get40]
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
      getMatchEvents,
      h.ipAt,h.stack,h.live,image,ok37,get37,ok38,get38,ok40,get40]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getMatchEvents,
      h.ipAt,h.stack,h.live,image,ok37,get37,ok38,get38,ok40,get40] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getMatchEvents,
      h.ipAt,h.stack,h.live,image,ok37,get37,ok38,get38,ok40,get40]


theorem createArgs (e : Boundary rights c s)
    (h : At c s t (c.base+220))
    (val40 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment rights c.base t (createArgsEvents c) u ∧ At c s u (c.base+245) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+64) (word (offset c.a.q))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+64 ∧
      u.regs.rdx = c.frame+88 := by
  have image := loaded e h.frame
  have ok45 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get45 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok46 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get46 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val40
  have ok47 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m47 := poke t.mem (c.frame+64) (word (offset c.a.q))
  have fr47 : Same c s m47 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image47 := loaded e fr47
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m47] at image ok45 get45 ok46 get46 ok47 image47
  let path : List (Fin 194) := [45, 46, 47, 48, 49]
  have run : Located c.base t path ∧ trace t path = (createArgsEvents c) ∧ (∀ o ∈ (createArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createArgsEvents,m47,
      h.ipAt,h.stack,h.live,image,ok45,get45,ok46,get46,ok47,image47]
  let u := roll t path
  have raw : u.mem = m47 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createArgsEvents,m47,
      h.ipAt,h.stack,h.live,image,ok45,get45,ok46,get46,ok47,image47]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+64) (word (offset c.a.q))) := by
    rw [raw]
    simp only [m47,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (word (offset c.a.q)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr47,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createArgsEvents,m47,
      h.ipAt,h.stack,h.live,image,ok45,get45,ok46,get46,ok47,image47]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createArgsEvents,m47,
      h.ipAt,h.stack,h.live,image,ok45,get45,ok46,get46,ok47,image47] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createArgsEvents,m47,
      h.ipAt,h.stack,h.live,image,ok45,get45,ok46,get46,ok47,image47]


theorem getSlot (e : Boundary rights c s)
    (h : At c s t (c.base+250))
    (val45 : (view t.mem).read64 (c.frame+88) = x) :
    ∃ u, Segment rights c.base t (getSlotEvents c) u ∧ At c s u (c.base+255) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok51 := (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get51 : peek t.mem (c.frame+88) = x := by
    rw [readView]
    exact val45
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok51 get51
  let path : List (Fin 194) := [51]
  have run : Located c.base t path ∧ trace t path = (getSlotEvents c) ∧ (∀ o ∈ (getSlotEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,
      h.ipAt,h.stack,h.live,image,ok51,get51]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,
      h.ipAt,h.stack,h.live,image,ok51,get51]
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
      getSlotEvents,
      h.ipAt,h.stack,h.live,image,ok51,get51]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,
      h.ipAt,h.stack,h.live,image,ok51,get51] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,
      h.ipAt,h.stack,h.live,image,ok51,get51]


theorem resetWords (e : Boundary rights c s)
    (h : At c s t (c.base+265))
    (val48 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q))
    (val51 : (view t.mem).read64 (c.a.input+8) = c.a.q.header) :
    ∃ u, Segment rights c.base t (resetWordsEvents c) u ∧ At c s u (c.base+308) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+64) ((c.a.q.header + 5))).write64 (c.frame+72) ((c.a.connection + 1632))) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok54 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get54 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok55 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get55 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val48
  have ok57 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get57 : peek t.mem (c.frame+56) = c.a.input := by
    rw [readView]
    exact h.saved.input
  have ok58 := (e.reads (c.a.input+8) (.inr (.inl .header)))
  have get58 : peek t.mem (c.a.input+8) = c.a.q.header := by
    rw [readView]
    exact val51
  have ok60 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m60 := poke t.mem (c.frame+64) ((c.a.q.header + 5))
  have fr60 : Same c s m60 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image60 := loaded e fr60
  have ok62 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m62 := poke m60 (c.frame+72) ((c.a.connection + 1632))
  have fr62 : Same c s m62 := Same.writeAt e fr60 (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m60,m62] at image ok54 get54 ok55 get55 ok57 get57 ok58 get58 ok60 image60 ok62
  let path : List (Fin 194) := [54, 55, 56, 57, 58, 59, 60, 61, 62]
  have run : Located c.base t path ∧ trace t path = (resetWordsEvents c) ∧ (∀ o ∈ (resetWordsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetWordsEvents,m60,m62,addr,
      h.ipAt,h.stack,h.live,image,ok54,get54,ok55,get55,ok57,get57,ok58,get58,ok60,image60,ok62]
  let u := roll t path
  have raw : u.mem = m62 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetWordsEvents,m60,m62,addr,
      h.ipAt,h.stack,h.live,image,ok54,get54,ok55,get55,ok57,get57,ok58,get58,ok60,image60,ok62]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+64) ((c.a.q.header + 5))).write64 (c.frame+72) ((c.a.connection + 1632))) := by
    rw [raw]
    simp only [m60,m62,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) ((c.a.q.header + 5))) 72 (by decide) (by decide) (by decide) ((c.a.connection + 1632)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr62,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetWordsEvents,m60,m62,addr,
      h.ipAt,h.stack,h.live,image,ok54,get54,ok55,get55,ok57,get57,ok58,get58,ok60,image60,ok62]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetWordsEvents,m60,m62,addr,
      h.ipAt,h.stack,h.live,image,ok54,get54,ok55,get55,ok57,get57,ok58,get58,ok60,image60,ok62] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetWordsEvents,m60,m62,addr,
      h.ipAt,h.stack,h.live,image,ok54,get54,ok55,get55,ok57,get57,ok58,get58,ok60,image60,ok62]


theorem resetArgs (e : Boundary rights c s)
    (h : At c s t (c.base+308))
    (val56 : (view t.mem).read64 (c.frame+72) = x) :
    ∃ u, Segment rights c.base t (resetArgsEvents c) u ∧ At c s u (c.base+318) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = x ∧
      u.regs.rsi = c.frame+64 := by
  have image := loaded e h.frame
  have ok63 := (e.reads (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  have get63 : peek t.mem (c.frame+72) = x := by
    rw [readView]
    exact val56
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok63 get63
  let path : List (Fin 194) := [63, 64]
  have run : Located c.base t path ∧ trace t path = (resetArgsEvents c) ∧ (∀ o ∈ (resetArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetArgsEvents,
      h.ipAt,h.stack,h.live,image,ok63,get63]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetArgsEvents,
      h.ipAt,h.stack,h.live,image,ok63,get63]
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
      resetArgsEvents,
      h.ipAt,h.stack,h.live,image,ok63,get63]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetArgsEvents,
      h.ipAt,h.stack,h.live,image,ok63,get63] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetArgsEvents,
      h.ipAt,h.stack,h.live,image,ok63,get63]


theorem indexArgs (e : Boundary rights c s)
    (h : At c s t (c.base+338)) :
    ∃ u, Segment rights c.base t (indexArgsEvents c) u ∧ At c s u (c.base+353) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+88 ∧
      u.regs.rdx = c.frame+96 := by
  have image := loaded e h.frame
  have ok69 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get69 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok69 get69
  let path : List (Fin 194) := [69, 70, 71]
  have run : Located c.base t path ∧ trace t path = (indexArgsEvents c) ∧ (∀ o ∈ (indexArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      indexArgsEvents,
      h.ipAt,h.stack,h.live,image,ok69,get69]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      indexArgsEvents,
      h.ipAt,h.stack,h.live,image,ok69,get69]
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
      indexArgsEvents,
      h.ipAt,h.stack,h.live,image,ok69,get69]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      indexArgsEvents,
      h.ipAt,h.stack,h.live,image,ok69,get69] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      indexArgsEvents,
      h.ipAt,h.stack,h.live,image,ok69,get69]


theorem setIndex (e : Boundary rights c s)
    (h : At c s t (c.base+358))
    (val67 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q))
    (val69 : (view t.mem).read64 (c.frame+96) = x) :
    ∃ u, Segment rights c.base t (setIndexEvents c) u ∧ At c s u (c.base+383) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1464) (x)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok73 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get73 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok74 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get74 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val67
  have ok76 := (e.reads (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  have get76 : peek t.mem (c.frame+96) = x := by
    rw [readView]
    exact val69
  have ok77 := (e.writes (c.a.connection+1464) (.inr (.field (i:=1464) (by decide))))
  let m77 := poke t.mem (c.a.connection+1464) (x)
  have fr77 : Same c s m77 := Same.writeAt e h.frame (.inr (.field (i:=1464) (by decide))) _
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m77] at image ok73 get73 ok74 get74 ok76 get76 ok77
  let path : List (Fin 194) := [73, 74, 75, 76, 77]
  have run : Located c.base t path ∧ trace t path = (setIndexEvents c) ∧ (∀ o ∈ (setIndexEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setIndexEvents,m77,addr,
      h.ipAt,h.stack,h.live,image,ok73,get73,ok74,get74,ok76,get76,ok77]
  let u := roll t path
  have raw : u.mem = m77 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setIndexEvents,m77,addr,
      h.ipAt,h.stack,h.live,image,ok73,get73,ok74,get74,ok76,get76,ok77]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1464) (x)) := by
    rw [raw]
    simp only [m77,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1464) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1464) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr77,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setIndexEvents,m77,addr,
      h.ipAt,h.stack,h.live,image,ok73,get73,ok74,get74,ok76,get76,ok77]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setIndexEvents,m77,addr,
      h.ipAt,h.stack,h.live,image,ok73,get73,ok74,get74,ok76,get76,ok77] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setIndexEvents,m77,addr,
      h.ipAt,h.stack,h.live,image,ok73,get73,ok74,get74,ok76,get76,ok77]


theorem dataFlag (e : Boundary rights c s)
    (h : At c s t (c.base+383))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = x)
    (in4 : t.regs.r8 = c.a.connection)
    (val72 : (view t.mem).read64 (c.a.input+8) = c.a.q.header) :
    ∃ u, Segment rights c.base t (dataFlagEvents c) u ∧ At c s u (c.base+396) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = (c.a.q.header &&& 7) := by
  have image := loaded e h.frame
  have ok78 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get78 : peek t.mem (c.frame+56) = c.a.input := by
    rw [readView]
    exact h.saved.input
  have ok79 := (e.reads (c.a.input+8) (.inr (.inl .header)))
  have get79 : peek t.mem (c.a.input+8) = c.a.q.header := by
    rw [readView]
    exact val72
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 in4 ok78 get78 ok79 get79
  let path : List (Fin 194) := [78, 79, 80]
  have run : Located c.base t path ∧ trace t path = (dataFlagEvents c) ∧ (∀ o ∈ (dataFlagEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok78,get78,ok79,get79]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok78,get78,ok79,get79]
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
      dataFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok78,get78,ok79,get79]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok78,get78,ok79,get79] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,in4,ok78,get78,ok79,get79]


theorem dataLength (e : Boundary rights c s)
    (h : At c s t (c.base+402))
    (in1 : t.regs.rsi = c.a.input)
    (in4 : t.regs.r8 = c.a.connection)
    (val75 : (view t.mem).read64 (c.a.input+16) = c.a.q.length) :
    ∃ u, Segment rights c.base t (dataLengthEvents c) u ∧ At c s u (c.base+406) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r10 = c.a.q.length := by
  have image := loaded e h.frame
  have ok83 := (e.reads (c.a.input+16) (.inr (.inl .length)))
  have get83 : peek t.mem (c.a.input+16) = c.a.q.length := by
    rw [readView]
    exact val75
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in1 in4 ok83 get83
  let path : List (Fin 194) := [83]
  have run : Located c.base t path ∧ trace t path = (dataLengthEvents c) ∧ (∀ o ∈ (dataLengthEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataLengthEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,ok83,get83]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataLengthEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,ok83,get83]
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
      dataLengthEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,ok83,get83]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataLengthEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,ok83,get83] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataLengthEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,ok83,get83]


theorem dropIndex (e : Boundary rights c s)
    (h : At c s t (c.base+416))
    (in4 : t.regs.r8 = c.a.connection) :
    ∃ u, Segment rights c.base t (dropIndexEvents c) u ∧ At c s u (c.base+430) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1464) ((-1#64))) := by
  have image := loaded e h.frame
  have ok87 := (e.writes (c.a.connection+1464) (.inr (.field (i:=1464) (by decide))))
  let m87 := poke t.mem (c.a.connection+1464) ((-1#64))
  have fr87 : Same c s m87 := Same.writeAt e h.frame (.inr (.field (i:=1464) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m87] at image in4 ok87
  let path : List (Fin 194) := [86, 87]
  have run : Located c.base t path ∧ trace t path = (dropIndexEvents c) ∧ (∀ o ∈ (dropIndexEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropIndexEvents,m87,
      h.ipAt,h.stack,h.live,image,in4,ok87]
  let u := roll t path
  have raw : u.mem = m87 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropIndexEvents,m87,
      h.ipAt,h.stack,h.live,image,in4,ok87]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1464) ((-1#64))) := by
    rw [raw]
    simp only [m87,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1464) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1464) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr87,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropIndexEvents,m87,
      h.ipAt,h.stack,h.live,image,in4,ok87]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropIndexEvents,m87,
      h.ipAt,h.stack,h.live,image,in4,ok87] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropIndexEvents,m87,
      h.ipAt,h.stack,h.live,image,in4,ok87]


end Libp2p.MplexFrame.X86_64
