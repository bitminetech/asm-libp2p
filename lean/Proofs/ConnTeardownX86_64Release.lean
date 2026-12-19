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

theorem releaseAddress (e : Boundary rights c s)
    (h : At c s t (c.base+957))
    (val196 : (view t.mem).read64 (c.a.connection+128) = c.a.q.rx.offset) :
    ∃ u, Segment rights c.base t (releaseAddressEvents c) u ∧ At c s u (c.base+977) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r9 = c.a.q.rx.offset := by
  have addr : word (conn c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok195 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get195 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok196 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get196 : peek t.mem (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    exact h.saved.offset
  have ok198 := (e.reads (c.a.connection+128) (.inr (.inl (.connField 128 (by decide) (by decide)))))
  have get198 : peek t.mem (c.a.connection+128) = c.a.q.rx.offset := by
    rw [readView]
    exact val196
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok195 get195 ok196 get196 ok198 get198
  let path : List (Fin 213) := [195, 196, 197, 198]
  have run : Located c.base t path ∧ trace t path = (releaseAddressEvents c) ∧ (∀ o ∈ (releaseAddressEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseAddressEvents,addr,
      h.ipAt,h.stack,h.live,image,ok195,get195,ok196,get196,ok198,get198]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseAddressEvents,addr,
      h.ipAt,h.stack,h.live,image,ok195,get195,ok196,get196,ok198,get198]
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
      releaseAddressEvents,addr,
      h.ipAt,h.stack,h.live,image,ok195,get195,ok196,get196,ok198,get198]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseAddressEvents,addr,
      h.ipAt,h.stack,h.live,image,ok195,get195,ok196,get196,ok198,get198] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseAddressEvents,addr,
      h.ipAt,h.stack,h.live,image,ok195,get195,ok196,get196,ok198,get198]

theorem releaseArgs (e : Boundary rights c s)
    (h : At c s t (c.base+977))
    (in0 : t.regs.rdi = c.a.state)
    (in5 : t.regs.r9 = c.a.q.rx.offset) :
    ∃ u, Segment rights c.base t (releaseArgsEvents c) u ∧ At c s u (c.base+987) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+64) (c.a.q.rx.offset)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+64 := by
  have image := loaded e h.frame
  have ok199 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m199 := poke t.mem (c.frame+64) (c.a.q.rx.offset)
  have fr199 : Same c s m199 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image199 := loaded e fr199
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m199] at image in0 in5 ok199 image199
  let path : List (Fin 213) := [199, 200]
  have run : Located c.base t path ∧ trace t path = (releaseArgsEvents c) ∧ (∀ o ∈ (releaseArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseArgsEvents,m199,
      h.ipAt,h.stack,h.live,image,in0,in5,ok199,image199]
  let u := roll t path
  have raw : u.mem = m199 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseArgsEvents,m199,
      h.ipAt,h.stack,h.live,image,in0,in5,ok199,image199]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+64) (c.a.q.rx.offset)) := by
    rw [raw]
    simp only [m199,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (c.a.q.rx.offset))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr199,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseArgsEvents,m199,
      h.ipAt,h.stack,h.live,image,in0,in5,ok199,image199]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseArgsEvents,m199,
      h.ipAt,h.stack,h.live,image,in0,in5,ok199,image199] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseArgsEvents,m199,
      h.ipAt,h.stack,h.live,image,in0,in5,ok199,image199]

theorem restoreAddress (e : Boundary rights c s)
    (h : At c s t (c.base+992)) :
    ∃ u, Segment rights c.base t (restoreAddressEvents c) u ∧ At c s u (c.base+1012) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = (0#64) := by
  have addr : word (conn c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok202 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get202 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok203 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get203 : peek t.mem (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    exact h.saved.offset
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok202 get202 ok203 get203
  let path : List (Fin 213) := [202, 203, 204, 205]
  have run : Located c.base t path ∧ trace t path = (restoreAddressEvents c) ∧ (∀ o ∈ (restoreAddressEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      restoreAddressEvents,addr,
      h.ipAt,h.stack,h.live,image,ok202,get202,ok203,get203]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      restoreAddressEvents,addr,
      h.ipAt,h.stack,h.live,image,ok202,get202,ok203,get203]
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
      restoreAddressEvents,addr,
      h.ipAt,h.stack,h.live,image,ok202,get202,ok203,get203]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      restoreAddressEvents,addr,
      h.ipAt,h.stack,h.live,image,ok202,get202,ok203,get203] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      restoreAddressEvents,addr,
      h.ipAt,h.stack,h.live,image,ok202,get202,ok203,get203]

theorem clearParser (e : Boundary rights c s)
    (h : At c s t (c.base+1012))
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = (0#64)) :
    ∃ u, Segment rights c.base t (clearParserEvents c) u ∧ At c s u (c.base+1040) ∧
      (view u.mem) = (((((view t.mem).write64 (c.a.connection+128) ((0#64))).write64 (c.a.connection+136) ((0#64))).write64 (c.a.connection+152) ((0#64))).write64 (c.a.connection+1624) ((0#64))) := by
  have image := loaded e h.frame
  have ok206 := (e.writes (c.a.connection+128) (.inr (.connField 128 (by decide) (by decide))))
  let m206 := poke t.mem (c.a.connection+128) ((0#64))
  have fr206 : Same c s m206 := Same.writeAt e h.frame (.inr (.connField 128 (by decide) (by decide))) _
  have image206 := loaded e fr206
  have ok207 := (e.writes (c.a.connection+136) (.inr (.connField 136 (by decide) (by decide))))
  let m207 := poke m206 (c.a.connection+136) ((0#64))
  have fr207 : Same c s m207 := Same.writeAt e fr206 (.inr (.connField 136 (by decide) (by decide))) _
  have image207 := loaded e fr207
  have ok208 := (e.writes (c.a.connection+152) (.inr (.connField 152 (by decide) (by decide))))
  let m208 := poke m207 (c.a.connection+152) ((0#64))
  have fr208 : Same c s m208 := Same.writeAt e fr207 (.inr (.connField 152 (by decide) (by decide))) _
  have image208 := loaded e fr208
  have ok209 := (e.writes (c.a.connection+1624) (.inr (.connField 1624 (by decide) (by decide))))
  let m209 := poke m208 (c.a.connection+1624) ((0#64))
  have fr209 : Same c s m209 := Same.writeAt e fr208 (.inr (.connField 1624 (by decide) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m206,m207,m208,m209] at image in4 in5 ok206 image206 ok207 image207 ok208 image208 ok209
  let path : List (Fin 213) := [206, 207, 208, 209]
  have run : Located c.base t path ∧ trace t path = (clearParserEvents c) ∧ (∀ o ∈ (clearParserEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      clearParserEvents,m206,m207,m208,m209,
      h.ipAt,h.stack,h.live,image,in4,in5,ok206,image206,ok207,image207,ok208,image208,ok209]
  let u := roll t path
  have raw : u.mem = m209 := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      clearParserEvents,m206,m207,m208,m209,
      h.ipAt,h.stack,h.live,image,in4,in5,ok206,image206,ok207,image207,ok208,image208,ok209]
  have mem : (view u.mem) = (((((view t.mem).write64 (c.a.connection+128) ((0#64))).write64 (c.a.connection+136) ((0#64))).write64 (c.a.connection+152) ((0#64))).write64 (c.a.connection+1624) ((0#64))) := by
    rw [raw]
    simp only [m206,m207,m208,m209,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.edit e (Slots.edit e (Slots.edit e (Slots.edit e h.saved (.connField 128 (by decide) (by decide)) ((0#64))) (.connField 136 (by decide) (by decide)) ((0#64))) (.connField 152 (by decide) (by decide)) ((0#64))) (.connField 1624 (by decide) (by decide)) ((0#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr209,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      clearParserEvents,m206,m207,m208,m209,
      h.ipAt,h.stack,h.live,image,in4,in5,ok206,image206,ok207,image207,ok208,image208,ok209]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      clearParserEvents,m206,m207,m208,m209,
      h.ipAt,h.stack,h.live,image,in4,in5,ok206,image206,ok207,image207,ok208,image208,ok209] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      clearParserEvents,m206,m207,m208,m209,
      h.ipAt,h.stack,h.live,image,in4,in5,ok206,image206,ok207,image207,ok208,image208,ok209]


end Libp2p.ConnTeardown.X86_64
