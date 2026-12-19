import Proofs.QDialFailedX86_64Shield
import Models.QDialFailedX86_64Sites

namespace Libp2p.QDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toSearch (e : Boundary rights c s) (h : At c s t (c.base+29))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (in2 : t.regs.rdx = c.frame+48) :
    ∃ u, Segment rights c.base t (searchCallEvents c) u ∧ Held c s u ∧ SearchSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.searchPC
  have wr := e.linkWrite
  simp [Call.search,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 35) := [6]
  have run : Located c.base t path ∧ trace t path = (searchCallEvents c) ∧ (∀ o ∈ (searchCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchCallEvents,Call.search,Call.searchRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.searchRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchCallEvents,Call.search,Call.searchRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have site : SearchSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchCallEvents,Call.search,Call.searchRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchCallEvents,Call.search,Call.searchRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchCallEvents,Call.search,Call.searchRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchCallEvents,Call.search,Call.searchRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchCallEvents,Call.search,Call.searchRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchCallEvents,Call.search,Call.searchRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr] using h.keep

theorem toReason (e : Boundary rights c s) (h : At c s t (c.base+97))
    (in0 : t.regs.rdi = (c.a.input + 8))
    (in1 : t.regs.rsi = c.frame+40) :
    ∃ u, Segment rights c.base t (reasonCallEvents c) u ∧ Held c s u ∧ ReasonSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.reasonPC
  have wr := e.linkWrite
  simp [Call.reason,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 35) := [23]
  have run : Located c.base t path ∧ trace t path = (reasonCallEvents c) ∧ (∀ o ∈ (reasonCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonCallEvents,Call.reason,Call.reasonRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.reasonRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonCallEvents,Call.reason,Call.reasonRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  have site : ReasonSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonCallEvents,Call.reason,Call.reasonRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonCallEvents,Call.reason,Call.reasonRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonCallEvents,Call.reason,Call.reasonRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonCallEvents,Call.reason,Call.reasonRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonCallEvents,Call.reason,Call.reasonRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      reasonCallEvents,Call.reason,Call.reasonRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr] using h.keep

theorem toTeardown (e : Boundary rights c s) (h : At c s t (c.base+122))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.frame+40)
    (in2 : t.regs.rdx = c.a.actions)
    (in3 : t.regs.rcx = c.a.now) :
    ∃ u, Segment rights c.base t (teardownCallEvents c) u ∧ Held c s u ∧ TeardownSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.teardownPC
  have wr := e.linkWrite
  simp [Call.teardown,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 35) := [28]
  have run : Located c.base t path ∧ trace t path = (teardownCallEvents c) ∧ (∀ o ∈ (teardownCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownCallEvents,Call.teardown,Call.teardownRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.teardownRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownCallEvents,Call.teardown,Call.teardownRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
  have site : TeardownSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownCallEvents,Call.teardown,Call.teardownRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownCallEvents,Call.teardown,Call.teardownRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownCallEvents,Call.teardown,Call.teardownRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownCallEvents,Call.teardown,Call.teardownRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownCallEvents,Call.teardown,Call.teardownRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownCallEvents,Call.teardown,Call.teardownRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,goal,wr] using h.keep

theorem toRelease (e : Boundary rights c s) (h : At c s t (c.base+137))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.frame+48) :
    ∃ u, Segment rights c.base t (releaseCallEvents c) u ∧ Held c s u ∧ ReleaseSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.releasePC
  have wr := e.linkWrite
  simp [Call.release,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 35) := [31]
  have run : Located c.base t path ∧ trace t path = (releaseCallEvents c) ∧ (∀ o ∈ (releaseCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseCallEvents,Call.release,Call.releaseRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.releaseRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseCallEvents,Call.release,Call.releaseRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  have site : ReleaseSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseCallEvents,Call.release,Call.releaseRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseCallEvents,Call.release,Call.releaseRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseCallEvents,Call.release,Call.releaseRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseCallEvents,Call.release,Call.releaseRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseCallEvents,Call.release,Call.releaseRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseCallEvents,Call.release,Call.releaseRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr] using h.keep


end Libp2p.QDialFailed.X86_64
