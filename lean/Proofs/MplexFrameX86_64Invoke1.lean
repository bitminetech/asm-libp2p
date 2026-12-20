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

theorem toSlotIndex (e : Boundary rights c s) (h : At c s t (c.base+353))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.frame+88)
    (in2 : t.regs.rdx = c.frame+96) :
    ∃ u, Segment rights c.base t (slotIndexCallEvents c) u ∧ Held c s u ∧ SlotIndexSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.slotIndexPC
  have wr := e.linkWrite
  simp [Call.slotIndex,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 194) := [72]
  have run : Located c.base t path ∧ trace t path = (slotIndexCallEvents c) ∧ (∀ o ∈ (slotIndexCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      slotIndexCallEvents,Call.slotIndex,Call.slotIndexRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.slotIndexRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      slotIndexCallEvents,Call.slotIndex,Call.slotIndexRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have site : SlotIndexSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      slotIndexCallEvents,Call.slotIndex,Call.slotIndexRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      slotIndexCallEvents,Call.slotIndex,Call.slotIndexRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      slotIndexCallEvents,Call.slotIndex,Call.slotIndexRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      slotIndexCallEvents,Call.slotIndex,Call.slotIndexRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      slotIndexCallEvents,Call.slotIndex,Call.slotIndexRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      slotIndexCallEvents,Call.slotIndex,Call.slotIndexRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr] using h.keep

theorem toFinishFrame (e : Boundary rights c s) (h : At c s t (c.base+935))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.frame+64)
    (in2 : t.regs.rdx = c.a.actions) :
    ∃ u, Segment rights c.base t (finishFrameCallEvents c) u ∧ Held c s u ∧ FinishFrameSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.finishFramePC
  have wr := e.linkWrite
  simp [Call.finishFrame,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 194) := [184]
  have run : Located c.base t path ∧ trace t path = (finishFrameCallEvents c) ∧ (∀ o ∈ (finishFrameCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishFrameCallEvents,Call.finishFrame,Call.finishFrameRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.finishFrameRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishFrameCallEvents,Call.finishFrame,Call.finishFrameRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have site : FinishFrameSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishFrameCallEvents,Call.finishFrame,Call.finishFrameRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishFrameCallEvents,Call.finishFrame,Call.finishFrameRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishFrameCallEvents,Call.finishFrame,Call.finishFrameRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishFrameCallEvents,Call.finishFrame,Call.finishFrameRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishFrameCallEvents,Call.finishFrame,Call.finishFrameRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      finishFrameCallEvents,Call.finishFrame,Call.finishFrameRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr] using h.keep

theorem toFail (e : Boundary rights c s) (h : At c s t (c.base+962))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (in2 : t.regs.rdx = c.a.actions)
    (in3 : t.regs.rcx = c.a.now) :
    ∃ u, Segment rights c.base t (failCallEvents c) u ∧ Held c s u ∧ FailSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.failPC
  have wr := e.linkWrite
  simp [Call.fail,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 194) := [190]
  have run : Located c.base t path ∧ trace t path = (failCallEvents c) ∧ (∀ o ∈ (failCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failCallEvents,Call.fail,Call.failRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.failRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failCallEvents,Call.fail,Call.failRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
  have site : FailSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failCallEvents,Call.fail,Call.failRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failCallEvents,Call.fail,Call.failRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failCallEvents,Call.fail,Call.failRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failCallEvents,Call.fail,Call.failRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failCallEvents,Call.fail,Call.failRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      failCallEvents,Call.fail,Call.failRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr] using h.keep


end Libp2p.MplexFrame.X86_64
