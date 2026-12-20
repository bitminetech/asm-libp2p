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


theorem setHeader (e : Boundary rights c s)
    (h : At c s t (c.base+929))
    (val179 : (view t.mem).read64 (c.frame+96) = x)
    (val180 : (view t.mem).read64 (c.frame+104) = y)
    (fit194 : c.a.editWord (x)) :
    ∃ u, Segment rights c.base t (setHeaderEvents c x) u ∧ At c s u (c.base+960) ∧
      (view u.mem) = ((view t.mem).write64 (x) (((y >>> 32) ||| ((1#64) <<< 32)))) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok188 := (e.reads (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  have get188 : peek t.mem (c.frame+96) = x := by
    rw [readView]
    exact val179
  have ok189 := (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get189 : peek t.mem (c.frame+104) = y := by
    rw [readView]
    exact val180
  have ok194 := (e.writes (x) (.inr fit194))
  let m194 := poke t.mem (x) (((y >>> 32) ||| ((1#64) <<< 32)))
  have fr194 : Same c s m194 := Same.writeAt e h.frame (.inr fit194) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m194] at image ok188 get188 ok189 get189 ok194
  let path : List (Fin 250) := [188, 189, 190, 191, 192, 193, 194]
  have run : Located c.base t path ∧ trace t path = (setHeaderEvents c x) ∧ (∀ o ∈ (setHeaderEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHeaderEvents,m194,
      h.ipAt,h.stack,h.live,image,ok188,get188,ok189,get189,ok194]
  let u := roll t path
  have raw : u.mem = m194 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHeaderEvents,m194,
      h.ipAt,h.stack,h.live,image,ok188,get188,ok189,get189,ok194]
  have mem : (view u.mem) = ((view t.mem).write64 (x) (((y >>> 32) ||| ((1#64) <<< 32)))) := by
    rw [raw]
    simp only [m194,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit194 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr194,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHeaderEvents,m194,
      h.ipAt,h.stack,h.live,image,ok188,get188,ok189,get189,ok194]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHeaderEvents,m194,
      h.ipAt,h.stack,h.live,image,ok188,get188,ok189,get189,ok194] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setHeaderEvents,m194,
      h.ipAt,h.stack,h.live,image,ok188,get188,ok189,get189,ok194]


theorem setOwner (e : Boundary rights c s)
    (h : At c s t (c.base+960))
    (in4 : t.regs.r8 = x)
    (fit196 : c.a.readWord (c.a.input))
    (val187 : (view t.mem).read64 (c.a.input) = word c.a.q.peer)
    (fit197 : c.a.editWord (x+8))
    (val189 : (view t.mem).read64 (c.frame+464) = y)
    (fit199 : c.a.editWord (x+16)) :
    ∃ u, Segment rights c.base t (setOwnerEvents c x) u ∧ At c s u (c.base+984) ∧
      (view u.mem) = (((view t.mem).write64 (x+8) (word c.a.q.peer)).write64 (x+16) (y)) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok195 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get195 : peek t.mem (c.frame+24) = c.a.input := by
    rw [readView]
    exact h.saved.input
  have ok196 := (e.reads (c.a.input) (.inr (.inl fit196)))
  have get196 : peek t.mem (c.a.input) = word c.a.q.peer := by
    rw [readView]
    exact val187
  have ok197 := (e.writes (x+8) (.inr fit197))
  let m197 := poke t.mem (x+8) (word c.a.q.peer)
  have fr197 : Same c s m197 := Same.writeAt e h.frame (.inr fit197) _
  have image197 := loaded e fr197
  have ok198 := (e.reads (c.frame+464) (.inl ⟨464,by decide,by decide,by decide,rfl⟩))
  have get198 : peek m197 (c.frame+464) = y := by
    rw [readView]
    simp only [m197,writeView]
    rw [Unchanged.whole (p:=c.frame+464) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨464,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit197 y hx))))]
    exact val189
  have ok199 := (e.writes (x+16) (.inr fit199))
  let m199 := poke m197 (x+16) (y)
  have fr199 : Same c s m199 := Same.writeAt e fr197 (.inr fit199) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m197,m199] at image in4 ok195 get195 ok196 get196 ok197 image197 ok198 get198 ok199
  let path : List (Fin 250) := [195, 196, 197, 198, 199]
  have run : Located c.base t path ∧ trace t path = (setOwnerEvents c x) ∧ (∀ o ∈ (setOwnerEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setOwnerEvents,m197,m199,
      h.ipAt,h.stack,h.live,image,in4,ok195,get195,ok196,get196,ok197,image197,ok198,get198,ok199]
  let u := roll t path
  have raw : u.mem = m199 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setOwnerEvents,m197,m199,
      h.ipAt,h.stack,h.live,image,in4,ok195,get195,ok196,get196,ok197,image197,ok198,get198,ok199]
  have mem : (view u.mem) = (((view t.mem).write64 (x+8) (word c.a.q.peer)).write64 (x+16) (y)) := by
    rw [raw]
    simp only [m197,m199,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit199 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit197 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr199,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setOwnerEvents,m197,m199,
      h.ipAt,h.stack,h.live,image,in4,ok195,get195,ok196,get196,ok197,image197,ok198,get198,ok199]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setOwnerEvents,m197,m199,
      h.ipAt,h.stack,h.live,image,in4,ok195,get195,ok196,get196,ok197,image197,ok198,get198,ok199] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setOwnerEvents,m197,m199,
      h.ipAt,h.stack,h.live,image,in4,ok195,get195,ok196,get196,ok197,image197,ok198,get198,ok199]


theorem setBody (e : Boundary rights c s)
    (h : At c s t (c.base+984))
    (in4 : t.regs.r8 = x)
    (val191 : (view t.mem).read64 (c.frame+472) = y)
    (fit201 : c.a.editWord (x+24))
    (val193 : (view t.mem).read64 (c.frame+80) = v)
    (fit203 : c.a.editWord (x+32)) :
    ∃ u, Segment rights c.base t (setBodyEvents c x) u ∧ At c s u (c.base+1005) ∧
      (view u.mem) = (((view t.mem).write64 (x+24) (y)).write64 (x+32) (v)) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok200 := (e.reads (c.frame+472) (.inl ⟨472,by decide,by decide,by decide,rfl⟩))
  have get200 : peek t.mem (c.frame+472) = y := by
    rw [readView]
    exact val191
  have ok201 := (e.writes (x+24) (.inr fit201))
  let m201 := poke t.mem (x+24) (y)
  have fr201 : Same c s m201 := Same.writeAt e h.frame (.inr fit201) _
  have image201 := loaded e fr201
  have ok202 := (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get202 : peek m201 (c.frame+80) = v := by
    rw [readView]
    simp only [m201,writeView]
    rw [Unchanged.whole (p:=c.frame+80) (keepStore _ _ (p:=x+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨80,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit201 y hx))))]
    exact val193
  have ok203 := (e.writes (x+32) (.inr fit203))
  let m203 := poke m201 (x+32) (v)
  have fr203 : Same c s m203 := Same.writeAt e fr201 (.inr fit203) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m201,m203] at image in4 ok200 get200 ok201 image201 ok202 get202 ok203
  let path : List (Fin 250) := [200, 201, 202, 203]
  have run : Located c.base t path ∧ trace t path = (setBodyEvents c x) ∧ (∀ o ∈ (setBodyEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setBodyEvents,m201,m203,
      h.ipAt,h.stack,h.live,image,in4,ok200,get200,ok201,image201,ok202,get202,ok203]
  let u := roll t path
  have raw : u.mem = m203 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setBodyEvents,m201,m203,
      h.ipAt,h.stack,h.live,image,in4,ok200,get200,ok201,image201,ok202,get202,ok203]
  have mem : (view u.mem) = (((view t.mem).write64 (x+24) (y)).write64 (x+32) (v)) := by
    rw [raw]
    simp only [m201,m203,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit203 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit201 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr203,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setBodyEvents,m201,m203,
      h.ipAt,h.stack,h.live,image,in4,ok200,get200,ok201,image201,ok202,get202,ok203]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setBodyEvents,m201,m203,
      h.ipAt,h.stack,h.live,image,in4,ok200,get200,ok201,image201,ok202,get202,ok203] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setBodyEvents,m201,m203,
      h.ipAt,h.stack,h.live,image,in4,ok200,get200,ok201,image201,ok202,get202,ok203]


theorem setTime (e : Boundary rights c s)
    (h : At c s t (c.base+1005))
    (in4 : t.regs.r8 = x)
    (fit205 : c.a.readWord (c.a.now))
    (val196 : (view t.mem).read64 (c.a.now) = c.a.q.now)
    (fit206 : c.a.editWord (x+40)) :
    ∃ u, Segment rights c.base t (setTimeEvents c x) u ∧ At c s u (c.base+1017) ∧
      (view u.mem) = ((view t.mem).write64 (x+40) (c.a.q.now)) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok204 := (e.reads (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  have get204 : peek t.mem (c.frame+40) = c.a.now := by
    rw [readView]
    exact h.saved.output
  have ok205 := (e.reads (c.a.now) (.inr (.inl fit205)))
  have get205 : peek t.mem (c.a.now) = c.a.q.now := by
    rw [readView]
    exact val196
  have ok206 := (e.writes (x+40) (.inr fit206))
  let m206 := poke t.mem (x+40) (c.a.q.now)
  have fr206 : Same c s m206 := Same.writeAt e h.frame (.inr fit206) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m206] at image in4 ok204 get204 ok205 get205 ok206
  let path : List (Fin 250) := [204, 205, 206]
  have run : Located c.base t path ∧ trace t path = (setTimeEvents c x) ∧ (∀ o ∈ (setTimeEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setTimeEvents,m206,
      h.ipAt,h.stack,h.live,image,in4,ok204,get204,ok205,get205,ok206]
  let u := roll t path
  have raw : u.mem = m206 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setTimeEvents,m206,
      h.ipAt,h.stack,h.live,image,in4,ok204,get204,ok205,get205,ok206]
  have mem : (view u.mem) = ((view t.mem).write64 (x+40) (c.a.q.now)) := by
    rw [raw]
    simp only [m206,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit206 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr206,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setTimeEvents,m206,
      h.ipAt,h.stack,h.live,image,in4,ok204,get204,ok205,get205,ok206]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setTimeEvents,m206,
      h.ipAt,h.stack,h.live,image,in4,ok204,get204,ok205,get205,ok206] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      setTimeEvents,m206,
      h.ipAt,h.stack,h.live,image,in4,ok204,get204,ok205,get205,ok206]


end Libp2p.RpcMsg.X86_64
