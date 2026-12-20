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


theorem clearWord (e : Boundary rights c s)
    (h : At c s t (c.base+886))
    (in4 : t.regs.r8 = x)
    (in5 : t.regs.r9 = y)
    (in6 : t.regs.r10 = v)
    (in7 : t.regs.r11 = 0#64)
    (fit176 : c.a.editWord (y)) :
    ∃ u, Segment rights c.base t (clearWordEvents c y) u ∧ At c s u (c.base+897) ∧
      (view u.mem) = ((view t.mem).write64 (y) (0#64)) ∧
      u.regs.r8 = x ∧
      u.regs.r9 = (y + 8) ∧
      u.regs.r10 = (v - 1) ∧
      u.regs.r11 = 0#64 := by
  have image := loaded e h.frame
  have ok176 := (e.writes (y) (.inr fit176))
  let m176 := poke t.mem (y) (0#64)
  have fr176 : Same c s m176 := Same.writeAt e h.frame (.inr fit176) _
  have image176 := loaded e fr176
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m176] at image in4 in5 in6 in7 ok176 image176
  let path : List (Fin 239) := [176, 177, 178]
  have run : Located c.base t path ∧ trace t path = (clearWordEvents c y) ∧ (∀ o ∈ (clearWordEvents c y), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      clearWordEvents,m176,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,in7,ok176,image176]
  let u := roll t path
  have raw : u.mem = m176 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      clearWordEvents,m176,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,in7,ok176,image176]
  have mem : (view u.mem) = ((view t.mem).write64 (y) (0#64)) := by
    rw [raw]
    simp only [m176,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=y) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit176 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr176,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      clearWordEvents,m176,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,in7,ok176,image176]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      clearWordEvents,m176,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,in7,ok176,image176] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      clearWordEvents,m176,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,in7,ok176,image176]


theorem startPublish (e : Boundary rights c s)
    (h : At c s t (c.base+903))
    (in4 : t.regs.r8 = x)
    (val171 : (view t.mem).read64 (c.frame+128) = y) :
    ∃ u, Segment rights c.base t (startPublishEvents c) u ∧ At c s u (c.base+926) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = c.frame+208 ∧
      u.regs.r9 = (x + 32) ∧
      u.regs.r10 = y := by
  have image := loaded e h.frame
  have ok184 := (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get184 : peek t.mem (c.frame+128) = y := by
    rw [readView]
    exact val171
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok184 get184
  let path : List (Fin 239) := [181, 182, 183, 184]
  have run : Located c.base t path ∧ trace t path = (startPublishEvents c) ∧ (∀ o ∈ (startPublishEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startPublishEvents,
      h.ipAt,h.stack,h.live,image,in4,ok184,get184]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startPublishEvents,
      h.ipAt,h.stack,h.live,image,in4,ok184,get184]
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
      startPublishEvents,
      h.ipAt,h.stack,h.live,image,in4,ok184,get184]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startPublishEvents,
      h.ipAt,h.stack,h.live,image,in4,ok184,get184] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startPublishEvents,
      h.ipAt,h.stack,h.live,image,in4,ok184,get184]


theorem addOne (e : Boundary rights c s)
    (h : At c s t (c.base+951))
    (val180 : (view t.mem).read64 (c.frame+104) = x)
    (fit193 : c.a.readWord (x+312))
    (val181 : (view t.mem).read64 (x+312) = y)
    (fit195 : c.a.editWord (x+312)) :
    ∃ u, Segment rights c.base t (addOneEvents c x) u ∧ At c s u (c.base+974) ∧
      (view u.mem) = ((view t.mem).write64 (x+312) ((y + 1))) := by
  have image := loaded e h.frame
  have ok192 := (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get192 : peek t.mem (c.frame+104) = x := by
    rw [readView]
    exact val180
  have ok193 := (e.reads (x+312) (.inr (.inl fit193)))
  have get193 : peek t.mem (x+312) = y := by
    rw [readView]
    exact val181
  have ok195 := (e.writes (x+312) (.inr fit195))
  let m195 := poke t.mem (x+312) ((y + 1))
  have fr195 : Same c s m195 := Same.writeAt e h.frame (.inr fit195) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m195] at image ok192 get192 ok193 get193 ok195
  let path : List (Fin 239) := [192, 193, 194, 195]
  have run : Located c.base t path ∧ trace t path = (addOneEvents c x) ∧ (∀ o ∈ (addOneEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addOneEvents,m195,
      h.ipAt,h.stack,h.live,image,ok192,get192,ok193,get193,ok195]
  let u := roll t path
  have raw : u.mem = m195 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addOneEvents,m195,
      h.ipAt,h.stack,h.live,image,ok192,get192,ok193,get193,ok195]
  have mem : (view u.mem) = ((view t.mem).write64 (x+312) ((y + 1))) := by
    rw [raw]
    simp only [m195,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+312) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit195 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr195,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addOneEvents,m195,
      h.ipAt,h.stack,h.live,image,ok192,get192,ok193,get193,ok195]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addOneEvents,m195,
      h.ipAt,h.stack,h.live,image,ok192,get192,ok193,get193,ok195] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      addOneEvents,m195,
      h.ipAt,h.stack,h.live,image,ok192,get192,ok193,get193,ok195]


theorem setFlags (e : Boundary rights c s)
    (h : At c s t (c.base+974))
    (val185 : (view t.mem).read64 (c.frame+96) = x)
    (fit197 : c.a.readWord (x))
    (val186 : (view t.mem).read64 (x) = y)
    (val188 : (view t.mem).read64 (c.frame+80) = v)
    (fit202 : c.a.editWord (x)) :
    ∃ u, Segment rights c.base t (setFlagsEvents c x) u ∧ At c s u (c.base+1001) ∧
      (view u.mem) = ((view t.mem).write64 (x) ((((y &&& (-25)) ||| v) ||| 1))) := by
  have image := loaded e h.frame
  have ok196 := (e.reads (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  have get196 : peek t.mem (c.frame+96) = x := by
    rw [readView]
    exact val185
  have ok197 := (e.reads (x) (.inr (.inl fit197)))
  have get197 : peek t.mem (x) = y := by
    rw [readView]
    exact val186
  have ok199 := (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get199 : peek t.mem (c.frame+80) = v := by
    rw [readView]
    exact val188
  have ok202 := (e.writes (x) (.inr fit202))
  let m202 := poke t.mem (x) ((((y &&& (-25)) ||| v) ||| 1))
  have fr202 : Same c s m202 := Same.writeAt e h.frame (.inr fit202) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m202] at image ok196 get196 ok197 get197 ok199 get199 ok202
  let path : List (Fin 239) := [196, 197, 198, 199, 200, 201, 202]
  have run : Located c.base t path ∧ trace t path = (setFlagsEvents c x) ∧ (∀ o ∈ (setFlagsEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setFlagsEvents,m202,
      h.ipAt,h.stack,h.live,image,ok196,get196,ok197,get197,ok199,get199,ok202]
  let u := roll t path
  have raw : u.mem = m202 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setFlagsEvents,m202,
      h.ipAt,h.stack,h.live,image,ok196,get196,ok197,get197,ok199,get199,ok202]
  have mem : (view u.mem) = ((view t.mem).write64 (x) ((((y &&& (-25)) ||| v) ||| 1))) := by
    rw [raw]
    simp only [m202,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit202 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr202,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setFlagsEvents,m202,
      h.ipAt,h.stack,h.live,image,ok196,get196,ok197,get197,ok199,get199,ok202]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setFlagsEvents,m202,
      h.ipAt,h.stack,h.live,image,ok196,get196,ok197,get197,ok199,get199,ok202] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setFlagsEvents,m202,
      h.ipAt,h.stack,h.live,image,ok196,get196,ok197,get197,ok199,get199,ok202]


end Libp2p.RpcSub.X86_64
