import Models.RpcMsgX86_64ExtraEvents
import Proofs.RpcMsgX86_64Scratch

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem startAction (e : Boundary rights c s)
    (h : At c s t (c.base+1065))
    (val209 : (view t.mem).read64 (c.frame+480) = x)
    (val210 : (view t.mem).read64 (c.frame+488) = y)
    (fit219 : c.a.editWord (x))
    (fit221 : c.a.editWord (x+8)) :
    ∃ u, Segment rights c.base t (startActionEvents c x) u ∧ At c s u (c.base+1095) ∧
      (view u.mem) = (((view t.mem).write64 (x) (y)).write64 (x+8) ((16#64))) ∧
      u.regs.r8 = x ∧
      u.regs.r10 = y := by
  have image := loaded e h.frame
  have ok217 := (e.reads (c.frame+480) (.inl ⟨480,by decide,by decide,by decide,rfl⟩))
  have get217 : peek t.mem (c.frame+480) = x := by
    rw [readView]
    exact val209
  have ok218 := (e.reads (c.frame+488) (.inl ⟨488,by decide,by decide,by decide,rfl⟩))
  have get218 : peek t.mem (c.frame+488) = y := by
    rw [readView]
    exact val210
  have ok219 := (e.writes (x) (.inr fit219))
  let m219 := poke t.mem (x) (y)
  have fr219 : Same c s m219 := Same.writeAt e h.frame (.inr fit219) _
  have image219 := loaded e fr219
  have ok221 := (e.writes (x+8) (.inr fit221))
  let m221 := poke m219 (x+8) ((16#64))
  have fr221 : Same c s m221 := Same.writeAt e fr219 (.inr fit221) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m219,m221] at image ok217 get217 ok218 get218 ok219 image219 ok221
  let path : List (Fin 250) := [217, 218, 219, 220, 221]
  have run : Located c.base t path ∧ trace t path = (startActionEvents c x) ∧ (∀ o ∈ (startActionEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startActionEvents,m219,m221,
      h.ipAt,h.stack,h.live,image,ok217,get217,ok218,get218,ok219,image219,ok221]
  let u := roll t path
  have raw : u.mem = m221 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startActionEvents,m219,m221,
      h.ipAt,h.stack,h.live,image,ok217,get217,ok218,get218,ok219,image219,ok221]
  have mem : (view u.mem) = (((view t.mem).write64 (x) (y)).write64 (x+8) ((16#64))) := by
    rw [raw]
    simp only [m219,m221,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit221 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit219 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr221,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startActionEvents,m219,m221,
      h.ipAt,h.stack,h.live,image,ok217,get217,ok218,get218,ok219,image219,ok221]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startActionEvents,m219,m221,
      h.ipAt,h.stack,h.live,image,ok217,get217,ok218,get218,ok219,image219,ok221] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startActionEvents,m219,m221,
      h.ipAt,h.stack,h.live,image,ok217,get217,ok218,get218,ok219,image219,ok221]


theorem giveHandles (e : Boundary rights c s)
    (h : At c s t (c.base+1095))
    (in4 : t.regs.r8 = x)
    (in6 : t.regs.r10 = y)
    (val214 : (view t.mem).read64 (c.frame+104) = v)
    (fit223 : c.a.editWord (x+16))
    (val216 : (view t.mem).read64 (c.frame+48) = handle c.a.q)
    (fit225 : c.a.editWord (x+24)) :
    ∃ u, Segment rights c.base t (giveHandlesEvents c x) u ∧ At c s u (c.base+1113) ∧
      (view u.mem) = (((view t.mem).write64 (x+16) (v)).write64 (x+24) (handle c.a.q)) ∧
      u.regs.r8 = x ∧
      u.regs.r10 = y := by
  have image := loaded e h.frame
  have ok222 := (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get222 : peek t.mem (c.frame+104) = v := by
    rw [readView]
    exact val214
  have ok223 := (e.writes (x+16) (.inr fit223))
  let m223 := poke t.mem (x+16) (v)
  have fr223 : Same c s m223 := Same.writeAt e h.frame (.inr fit223) _
  have image223 := loaded e fr223
  have ok224 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get224 : peek m223 (c.frame+48) = handle c.a.q := by
    rw [readView]
    simp only [m223,writeView]
    rw [Unchanged.whole (p:=c.frame+48) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit223 y hx))))]
    exact val216
  have ok225 := (e.writes (x+24) (.inr fit225))
  let m225 := poke m223 (x+24) (handle c.a.q)
  have fr225 : Same c s m225 := Same.writeAt e fr223 (.inr fit225) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m223,m225] at image in4 in6 ok222 get222 ok223 image223 ok224 get224 ok225
  let path : List (Fin 250) := [222, 223, 224, 225]
  have run : Located c.base t path ∧ trace t path = (giveHandlesEvents c x) ∧ (∀ o ∈ (giveHandlesEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      giveHandlesEvents,m223,m225,
      h.ipAt,h.stack,h.live,image,in4,in6,ok222,get222,ok223,image223,ok224,get224,ok225]
  let u := roll t path
  have raw : u.mem = m225 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      giveHandlesEvents,m223,m225,
      h.ipAt,h.stack,h.live,image,in4,in6,ok222,get222,ok223,image223,ok224,get224,ok225]
  have mem : (view u.mem) = (((view t.mem).write64 (x+16) (v)).write64 (x+24) (handle c.a.q)) := by
    rw [raw]
    simp only [m223,m225,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit225 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit223 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr225,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      giveHandlesEvents,m223,m225,
      h.ipAt,h.stack,h.live,image,in4,in6,ok222,get222,ok223,image223,ok224,get224,ok225]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      giveHandlesEvents,m223,m225,
      h.ipAt,h.stack,h.live,image,in4,in6,ok222,get222,ok223,image223,ok224,get224,ok225] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      giveHandlesEvents,m223,m225,
      h.ipAt,h.stack,h.live,image,in4,in6,ok222,get222,ok223,image223,ok224,get224,ok225]


theorem giveBody (e : Boundary rights c s) (off len n : Word)
    (h : At c s t (c.base+1113))
    (in4 : t.regs.r8 = x)
    (in6 : t.regs.r10 = y)
    (val218 : (view t.mem).read64 (c.frame+472) = off)
    (fit227 : c.a.editWord (x+32))
    (val220 : (view t.mem).read64 (c.frame+80) = len)
    (fit229 : c.a.editWord (x+40))
    (val222 : (view t.mem).read64 (c.frame+128) = n)
    (fit231 : c.a.editWord (x+48)) :
    ∃ u, Segment rights c.base t (giveBodyEvents c x) u ∧ At c s u (c.base+1146) ∧
      (view u.mem) = ((((view t.mem).write64 (x+32) (off)).write64 (x+40) (len)).write64 (x+48) (n)) ∧
      u.regs.r8 = x ∧
      u.regs.r10 = y := by
  have image := loaded e h.frame
  have ok226 := (e.reads (c.frame+472) (.inl ⟨472,by decide,by decide,by decide,rfl⟩))
  have get226 : peek t.mem (c.frame+472) = off := by
    rw [readView]
    exact val218
  have ok227 := (e.writes (x+32) (.inr fit227))
  let m227 := poke t.mem (x+32) (off)
  have fr227 : Same c s m227 := Same.writeAt e h.frame (.inr fit227) _
  have image227 := loaded e fr227
  have ok228 := (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get228 : peek m227 (c.frame+80) = len := by
    rw [readView]
    simp only [m227,writeView]
    rw [Unchanged.whole (p:=c.frame+80) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨80,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit227 y hx))))]
    exact val220
  have ok229 := (e.writes (x+40) (.inr fit229))
  let m229 := poke m227 (x+40) (len)
  have fr229 : Same c s m229 := Same.writeAt e fr227 (.inr fit229) _
  have image229 := loaded e fr229
  have ok230 := (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get230 : peek m229 (c.frame+128) = n := by
    rw [readView]
    simp only [m227,m229,writeView]
    rw [Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=x+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit229 y hx)))), Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit227 y hx))))]
    exact val222
  have ok231 := (e.writes (x+48) (.inr fit231))
  let m231 := poke m229 (x+48) (n)
  have fr231 : Same c s m231 := Same.writeAt e fr229 (.inr fit231) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m227,m229,m231] at image in4 in6 ok226 get226 ok227 image227 ok228 get228 ok229 image229 ok230 get230 ok231
  let path : List (Fin 250) := [226, 227, 228, 229, 230, 231]
  have run : Located c.base t path ∧ trace t path = (giveBodyEvents c x) ∧ (∀ o ∈ (giveBodyEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      giveBodyEvents,m227,m229,m231,
      h.ipAt,h.stack,h.live,image,in4,in6,ok226,get226,ok227,image227,ok228,get228,ok229,image229,ok230,get230,ok231]
  let u := roll t path
  have raw : u.mem = m231 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      giveBodyEvents,m227,m229,m231,
      h.ipAt,h.stack,h.live,image,in4,in6,ok226,get226,ok227,image227,ok228,get228,ok229,image229,ok230,get230,ok231]
  have mem : (view u.mem) = ((((view t.mem).write64 (x+32) (off)).write64 (x+40) (len)).write64 (x+48) (n)) := by
    rw [raw]
    simp only [m227,m229,m231,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit231 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit229 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit227 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr231,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      giveBodyEvents,m227,m229,m231,
      h.ipAt,h.stack,h.live,image,in4,in6,ok226,get226,ok227,image227,ok228,get228,ok229,image229,ok230,get230,ok231]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      giveBodyEvents,m227,m229,m231,
      h.ipAt,h.stack,h.live,image,in4,in6,ok226,get226,ok227,image227,ok228,get228,ok229,image229,ok230,get230,ok231] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      giveBodyEvents,m227,m229,m231,
      h.ipAt,h.stack,h.live,image,in4,in6,ok226,get226,ok227,image227,ok228,get228,ok229,image229,ok230,get230,ok231]


end Libp2p.RpcMsg.X86_64
