import Proofs.RpcPartialX86_64Shield
import Models.RpcPartialX86_64Sites

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toNextField (e : Boundary rights c s) (h : At c s t (c.base+233))
    (in0 : t.regs.rdi = x)
    (in1 : t.regs.rsi = c.frame+144) :
    ∃ u, Segment rights c.base t (nextFieldCallEvents c) u ∧ Held c s u ∧ NextFieldSite c x u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.nextFieldPC
  have wr := e.linkWrite
  simp [Call.nextField,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 205) := [46]
  have run : Located c.base t path ∧ trace t path = (nextFieldCallEvents c) ∧ (∀ o ∈ (nextFieldCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextFieldCallEvents,Call.nextField,Call.nextFieldRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.nextFieldRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextFieldCallEvents,Call.nextField,Call.nextFieldRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  have site : NextFieldSite c x u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextFieldCallEvents,Call.nextField,Call.nextFieldRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextFieldCallEvents,Call.nextField,Call.nextFieldRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextFieldCallEvents,Call.nextField,Call.nextFieldRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextFieldCallEvents,Call.nextField,Call.nextFieldRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextFieldCallEvents,Call.nextField,Call.nextFieldRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      nextFieldCallEvents,Call.nextField,Call.nextFieldRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,goal,wr] using h.keep

theorem toDigest (e : Boundary rights c s) (h : At c s t (c.base+560))
    (in0 : t.regs.rdi = c.frame+208)
    (in1 : t.regs.rsi = c.frame+192)
    (in2 : t.regs.rdx = c.frame+200) :
    ∃ u, Segment rights c.base t (digestCallEvents c) u ∧ Held c s u ∧ DigestSite c u ∧
    Untouched c.a (view t.mem) (view u.mem) ∧ Beyond c (view t.mem) (view u.mem) := by
  have image := loaded e h.frame
  have goal := e.digestPC
  have wr := e.linkWrite
  simp [Call.digest,BitVec.sub_eq_add_neg] at goal wr
  let path : List (Fin 205) := [109]
  have run : Located c.base t path ∧ trace t path = (digestCallEvents c) ∧ (∀ o ∈ (digestCallEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      digestCallEvents,Call.digest,Call.digestRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  let u := roll t path
  have raw : u.mem = poke t.mem (c.frame-8) c.digestRet := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      digestCallEvents,Call.digest,Call.digestRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have site : DigestSite c u := by
    constructor
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      digestCallEvents,Call.digest,Call.digestRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      digestCallEvents,Call.digest,Call.digestRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
    · unfold ret
      rw [raw,show u.regs.rsp = c.frame-8 by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      digestCallEvents,Call.digest,Call.digestRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]]
      exact localRead _ _ _
    all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      digestCallEvents,Call.digest,Call.digestRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  have beyond : Beyond c (view t.mem) (view u.mem) := by rw [raw]; exact protect t _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨?_,by rw [raw];exact protectFrame h.frame _,?_,Slots.keep e h.saved beyond⟩,
    site,by rw [raw]; exact protectArgs e t _,beyond⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      digestCallEvents,Call.digest,Call.digestRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      digestCallEvents,Call.digest,Call.digestRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2,goal,wr] using h.keep


end Libp2p.RpcPartial.X86_64
