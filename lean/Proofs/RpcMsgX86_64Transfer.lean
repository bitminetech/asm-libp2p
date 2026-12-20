import Models.RpcMsgX86_64Events
import Proofs.RpcMsgX86_64Byte

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem stageOne (e : Boundary rights c s) (h : At c s t (c.base+440)) (val : Byte)
    (src : t.regs.r8 = x) (dst : t.regs.r9 = y) (len : t.regs.r10 = v)
    (rd : c.stackBytes x ∨ c.a.data x) (wr : c.owned y) (away : ¬protectedByte c y)
    (data : (view t.mem).read8 x = val) :
    ∃ u, Segment rights c.base t (stageOneEvents c x y) u ∧ At c s u (c.base+447) ∧
      (view u.mem) = (view t.mem).write8 y val ∧
      u.regs.r8 = x ∧ u.regs.r9 = y ∧ u.regs.r10 = v := by
  have image := loaded e h.frame
  have canRead := e.byteReads x rd
  have canWrite := e.byteWrites y wr
  have low : Value.trunc .b (Value.zext .b (t.mem.readSize .b x)) = val.setWidth 64 := by
    change t.mem.read x = val at data
    simp [data,Mem.readSize,Mem.readN,Size.bytes,Value.zext,Value.trunc,Size.bits]
    exact (show ∀ b : BitVec 8, b.setWidth 64 &&& Size.b.mask &&& Size.b.mask = b.setWidth 64 by decide +kernel) val
  let path : List (Fin 250) := [84, 85]
  have run : Located c.base t path ∧ trace t path = (stageOneEvents c x y) ∧ (∀ o ∈ (stageOneEvents c x y), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      stageOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]
  let u := roll t path
  have raw : u.mem = t.mem.writeSize .b y (val.setWidth 64) := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      stageOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]
  have mem : (view u.mem) = (view t.mem).write8 y val := by
    rw [raw]
    exact byteViewStore _ _ _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw];exact single h.frame wr val,?_,
    by rw [mem];exact h.saved.byteAt y val away⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      stageOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      stageOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      stageOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]


theorem copyDataOne (e : Boundary rights c s) (h : At c s t (c.base+904)) (val : Byte)
    (src : t.regs.r8 = x) (dst : t.regs.r9 = y) (len : t.regs.r10 = v)
    (rd : c.stackBytes x ∨ c.a.data x) (wr : c.owned y) (away : ¬protectedByte c y)
    (data : (view t.mem).read8 x = val) :
    ∃ u, Segment rights c.base t (copyDataOneEvents c x y) u ∧ At c s u (c.base+911) ∧
      (view u.mem) = (view t.mem).write8 y val ∧
      u.regs.r8 = x ∧ u.regs.r9 = y ∧ u.regs.r10 = v := by
  have image := loaded e h.frame
  have canRead := e.byteReads x rd
  have canWrite := e.byteWrites y wr
  have low : Value.trunc .b (Value.zext .b (t.mem.readSize .b x)) = val.setWidth 64 := by
    change t.mem.read x = val at data
    simp [data,Mem.readSize,Mem.readN,Size.bytes,Value.zext,Value.trunc,Size.bits]
    exact (show ∀ b : BitVec 8, b.setWidth 64 &&& Size.b.mask &&& Size.b.mask = b.setWidth 64 by decide +kernel) val
  let path : List (Fin 250) := [181, 182]
  have run : Located c.base t path ∧ trace t path = (copyDataOneEvents c x y) ∧ (∀ o ∈ (copyDataOneEvents c x y), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyDataOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]
  let u := roll t path
  have raw : u.mem = t.mem.writeSize .b y (val.setWidth 64) := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyDataOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]
  have mem : (view u.mem) = (view t.mem).write8 y val := by
    rw [raw]
    exact byteViewStore _ _ _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw];exact single h.frame wr val,?_,
    by rw [mem];exact h.saved.byteAt y val away⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyDataOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyDataOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyDataOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]


theorem publishOne (e : Boundary rights c s) (h : At c s t (c.base+1186)) (val : Byte)
    (src : t.regs.r8 = x) (dst : t.regs.r9 = y) (len : t.regs.r10 = v)
    (rd : c.stackBytes x ∨ c.a.data x) (wr : c.owned y) (away : ¬protectedByte c y)
    (data : (view t.mem).read8 x = val) :
    ∃ u, Segment rights c.base t (publishOneEvents c x y) u ∧ At c s u (c.base+1193) ∧
      (view u.mem) = (view t.mem).write8 y val ∧
      u.regs.r8 = x ∧ u.regs.r9 = y ∧ u.regs.r10 = v := by
  have image := loaded e h.frame
  have canRead := e.byteReads x rd
  have canWrite := e.byteWrites y wr
  have low : Value.trunc .b (Value.zext .b (t.mem.readSize .b x)) = val.setWidth 64 := by
    change t.mem.read x = val at data
    simp [data,Mem.readSize,Mem.readN,Size.bytes,Value.zext,Value.trunc,Size.bits]
    exact (show ∀ b : BitVec 8, b.setWidth 64 &&& Size.b.mask &&& Size.b.mask = b.setWidth 64 by decide +kernel) val
  let path : List (Fin 250) := [240, 241]
  have run : Located c.base t path ∧ trace t path = (publishOneEvents c x y) ∧ (∀ o ∈ (publishOneEvents c x y), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      publishOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]
  let u := roll t path
  have raw : u.mem = t.mem.writeSize .b y (val.setWidth 64) := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      publishOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]
  have mem : (view u.mem) = (view t.mem).write8 y val := by
    rw [raw]
    exact byteViewStore _ _ _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw];exact single h.frame wr val,?_,
    by rw [mem];exact h.saved.byteAt y val away⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      publishOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      publishOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      publishOneEvents,
      image,h.ipAt,h.stack,h.live,src,dst,len,canRead,canWrite,low]


end Libp2p.RpcMsg.X86_64
