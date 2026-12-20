import Models.RpcSubX86_64Updates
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


theorem meshBit (e : Boundary rights c s)
    (h : At c s t (c.base+1006))
    (val194 : (view t.mem).read64 (c.frame+96) = x)
    (fit205 : c.a.readWord (x))
    (val195 : (view t.mem).read64 (x) = y) :
    ∃ u, Segment rights c.base t (meshBitEvents c x) u ∧ At c s u (c.base+1018) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = x ∧
      u.regs.r10 = (y &&& 2) := by
  have image := loaded e h.frame
  have ok204 := (e.reads (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  have get204 : peek t.mem (c.frame+96) = x := by
    rw [readView]
    exact val194
  have ok205 := (e.reads (x) (.inr (.inl fit205)))
  have get205 : peek t.mem (x) = y := by
    rw [readView]
    exact val195
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok204 get204 ok205 get205
  let path : List (Fin 239) := [204, 205, 206]
  have run : Located c.base t path ∧ trace t path = (meshBitEvents c x) ∧ (∀ o ∈ (meshBitEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      meshBitEvents,
      h.ipAt,h.stack,h.live,image,ok204,get204,ok205,get205]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      meshBitEvents,
      h.ipAt,h.stack,h.live,image,ok204,get204,ok205,get205]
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
      meshBitEvents,
      h.ipAt,h.stack,h.live,image,ok204,get204,ok205,get205]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      meshBitEvents,
      h.ipAt,h.stack,h.live,image,ok204,get204,ok205,get205] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      meshBitEvents,
      h.ipAt,h.stack,h.live,image,ok204,get204,ok205,get205]


theorem removeArgs (e : Boundary rights c s)
    (h : At c s t (c.base+1024))
    (in0 : t.regs.rdi = y)
    (val198 : (view t.mem).read64 (c.frame+104) = x) :
    ∃ u, Segment rights c.base t (removeArgsEvents c) u ∧ At c s u (c.base+1046) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = y ∧
      u.regs.rsi = x ∧
      u.regs.rdx = c.a.now ∧
      u.regs.rcx = (c.a.state + 920) := by
  have image := loaded e h.frame
  have ok209 := (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get209 : peek t.mem (c.frame+104) = x := by
    rw [readView]
    exact val198
  have ok210 := (e.reads (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  have get210 : peek t.mem (c.frame+40) = c.a.now := by
    rw [readView]
    exact h.saved.output
  have ok211 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get211 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 ok209 get209 ok210 get210 ok211 get211
  let path : List (Fin 239) := [209, 210, 211, 212]
  have run : Located c.base t path ∧ trace t path = (removeArgsEvents c) ∧ (∀ o ∈ (removeArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      removeArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok209,get209,ok210,get210,ok211,get211]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      removeArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok209,get209,ok210,get210,ok211,get211]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      removeArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok209,get209,ok210,get210,ok211,get211]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      removeArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok209,get209,ok210,get210,ok211,get211] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      removeArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,ok209,get209,ok210,get210,ok211,get211]


theorem dropFanout (e : Boundary rights c s) (flags fanout : Word)
    (h : At c s t (c.base+1051))
    (val204 : (view t.mem).read64 (c.frame+96) = x)
    (val205 : (view t.mem).read64 (c.frame+104) = y)
    (fit216 : c.a.readWord (x))
    (val206 : (view t.mem).read64 (x) = flags)
    (fit220 : c.a.readWord (y+296))
    (val210 : (view t.mem).read64 (y+296) = fanout)
    (fit222 : c.a.editWord (y+296))
    (fit224 : c.a.editWord (x)) :
    ∃ u, Segment rights c.base t (dropFanoutEvents c x y) u ∧ At c s u (c.base+1099) ∧
      (view u.mem) = (((view t.mem).write64 (y+296) ((fanout - ((flags >>> 2) &&& 1)))).write64 (x) ((flags &&& (-32)))) ∧
      u.regs.rsi = y ∧
      u.regs.r10 = (fanout - ((flags >>> 2) &&& 1)) := by
  have image := loaded e h.frame
  have ok214 := (e.reads (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  have get214 : peek t.mem (c.frame+96) = x := by
    rw [readView]
    exact val204
  have ok215 := (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get215 : peek t.mem (c.frame+104) = y := by
    rw [readView]
    exact val205
  have ok216 := (e.reads (x) (.inr (.inl fit216)))
  have get216 : peek t.mem (x) = flags := by
    rw [readView]
    exact val206
  have ok220 := (e.reads (y+296) (.inr (.inl fit220)))
  have get220 : peek t.mem (y+296) = fanout := by
    rw [readView]
    exact val210
  have ok222 := (e.writes (y+296) (.inr fit222))
  let m222 := poke t.mem (y+296) ((fanout - ((flags >>> 2) &&& 1)))
  have fr222 : Same c s m222 := Same.writeAt e h.frame (.inr fit222) _
  have image222 := loaded e fr222
  have ok224 := (e.writes (x) (.inr fit224))
  let m224 := poke m222 (x) ((flags &&& (-32)))
  have fr224 : Same c s m224 := Same.writeAt e fr222 (.inr fit224) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m222,m224] at image ok214 get214 ok215 get215 ok216 get216 ok220 get220 ok222 image222 ok224
  let path : List (Fin 239) := [214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224]
  have run : Located c.base t path ∧ trace t path = (dropFanoutEvents c x y) ∧ (∀ o ∈ (dropFanoutEvents c x y), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropFanoutEvents,m222,m224,
      h.ipAt,h.stack,h.live,image,ok214,get214,ok215,get215,ok216,get216,ok220,get220,ok222,image222,ok224]
  let u := roll t path
  have raw : u.mem = m224 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropFanoutEvents,m222,m224,
      h.ipAt,h.stack,h.live,image,ok214,get214,ok215,get215,ok216,get216,ok220,get220,ok222,image222,ok224]
  have mem : (view u.mem) = (((view t.mem).write64 (y+296) ((fanout - ((flags >>> 2) &&& 1)))).write64 (x) ((flags &&& (-32)))) := by
    rw [raw]
    simp only [m222,m224,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit224 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=y+296) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit222 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr224,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropFanoutEvents,m222,m224,
      h.ipAt,h.stack,h.live,image,ok214,get214,ok215,get215,ok216,get216,ok220,get220,ok222,image222,ok224]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropFanoutEvents,m222,m224,
      h.ipAt,h.stack,h.live,image,ok214,get214,ok215,get215,ok216,get216,ok220,get220,ok222,image222,ok224] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dropFanoutEvents,m222,m224,
      h.ipAt,h.stack,h.live,image,ok214,get214,ok215,get215,ok216,get216,ok220,get220,ok222,image222,ok224]


end Libp2p.RpcSub.X86_64
