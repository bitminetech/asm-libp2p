import Proofs.MplexFrameX86_64Shield
import Models.MplexFrameX86_64Sites

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toFind (e : Boundary rights c s) (h : At c s t (c.base+181))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.frame+64)
    (in2 : t.regs.rdx = c.frame+88) :
    ∃ u, Segment rights c.base t (findCallEvents c) u ∧ Held c s u ∧ FindSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.findPC
  have wr := e.linkWrite
  simp [Call.find,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 194) := [36]
  have run : Located c.base t path ∧ trace t path = (findCallEvents c) ∧ (∀ o ∈ (findCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.findRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have site : FindSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr] using h.keep

theorem toCreate (e : Boundary rights c s) (h : At c s t (c.base+245))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.frame+64)
    (in2 : t.regs.rdx = c.frame+88) :
    ∃ u, Segment rights c.base t (createCallEvents c) u ∧ Held c s u ∧ CreateSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.createPC
  have wr := e.linkWrite
  simp [Call.create,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 194) := [50]
  have run : Located c.base t path ∧ trace t path = (createCallEvents c) ∧ (∀ o ∈ (createCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createCallEvents,Call.create,Call.createRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.createRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createCallEvents,Call.create,Call.createRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have site : CreateSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createCallEvents,Call.create,Call.createRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createCallEvents,Call.create,Call.createRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createCallEvents,Call.create,Call.createRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createCallEvents,Call.create,Call.createRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createCallEvents,Call.create,Call.createRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      createCallEvents,Call.create,Call.createRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr] using h.keep

theorem toReset (e : Boundary rights c s) (h : At c s t (c.base+318))
    (in0 : t.regs.rdi = c.a.connection+1632)
    (in1 : t.regs.rsi = c.frame+64) :
    ∃ u, Segment rights c.base t (resetCallEvents c) u ∧ Held c s u ∧ ResetSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.resetPC
  have wr := e.linkWrite
  simp [Call.reset,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 194) := [65]
  have run : Located c.base t path ∧ trace t path = (resetCallEvents c) ∧ (∀ o ∈ (resetCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetCallEvents,Call.reset,Call.resetRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.resetRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetCallEvents,Call.reset,Call.resetRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  have site : ResetSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetCallEvents,Call.reset,Call.resetRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetCallEvents,Call.reset,Call.resetRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetCallEvents,Call.reset,Call.resetRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetCallEvents,Call.reset,Call.resetRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetCallEvents,Call.reset,Call.resetRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      resetCallEvents,Call.reset,Call.resetRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr] using h.keep


end Libp2p.MplexFrame.X86_64
