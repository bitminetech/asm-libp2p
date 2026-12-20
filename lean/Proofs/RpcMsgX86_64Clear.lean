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


theorem eraseFirst (e : Boundary rights c s)
    (h : At c s t (c.base+1017))
    (in4 : t.regs.r8 = x)
    (fit208 : c.a.editWord (x+48))
    (fit209 : c.a.editWord (x+56))
    (fit210 : c.a.editWord (x+64)) :
    ∃ u, Segment rights c.base t (eraseFirstEvents c x) u ∧ At c s u (c.base+1036) ∧
      (view u.mem) = ((((view t.mem).write64 (x+48) ((0#64))).write64 (x+56) ((0#64))).write64 (x+64) ((0#64))) ∧
      u.regs.r8 = x ∧
      u.regs.r9 = (0#64) := by
  have image := loaded e h.frame
  have ok208 := (e.writes (x+48) (.inr fit208))
  let m208 := poke t.mem (x+48) ((0#64))
  have fr208 : Same c s m208 := Same.writeAt e h.frame (.inr fit208) _
  have image208 := loaded e fr208
  have ok209 := (e.writes (x+56) (.inr fit209))
  let m209 := poke m208 (x+56) ((0#64))
  have fr209 : Same c s m209 := Same.writeAt e fr208 (.inr fit209) _
  have image209 := loaded e fr209
  have ok210 := (e.writes (x+64) (.inr fit210))
  let m210 := poke m209 (x+64) ((0#64))
  have fr210 : Same c s m210 := Same.writeAt e fr209 (.inr fit210) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m208,m209,m210] at image in4 ok208 image208 ok209 image209 ok210
  let path : List (Fin 250) := [207, 208, 209, 210]
  have run : Located c.base t path ∧ trace t path = (eraseFirstEvents c x) ∧ (∀ o ∈ (eraseFirstEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      eraseFirstEvents,m208,m209,m210,
      h.ipAt,h.stack,h.live,image,in4,ok208,image208,ok209,image209,ok210]
  let u := roll t path
  have raw : u.mem = m210 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      eraseFirstEvents,m208,m209,m210,
      h.ipAt,h.stack,h.live,image,in4,ok208,image208,ok209,image209,ok210]
  have mem : (view u.mem) = ((((view t.mem).write64 (x+48) ((0#64))).write64 (x+56) ((0#64))).write64 (x+64) ((0#64))) := by
    rw [raw]
    simp only [m208,m209,m210,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+64) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit210 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit209 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit208 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr210,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      eraseFirstEvents,m208,m209,m210,
      h.ipAt,h.stack,h.live,image,in4,ok208,image208,ok209,image209,ok210]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      eraseFirstEvents,m208,m209,m210,
      h.ipAt,h.stack,h.live,image,in4,ok208,image208,ok209,image209,ok210] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      eraseFirstEvents,m208,m209,m210,
      h.ipAt,h.stack,h.live,image,in4,ok208,image208,ok209,image209,ok210]


theorem eraseLast (e : Boundary rights c s)
    (h : At c s t (c.base+1036))
    (in4 : t.regs.r8 = x)
    (in5 : t.regs.r9 = 0#64)
    (fit211 : c.a.editWord (x+72))
    (fit212 : c.a.editWord (x+80))
    (fit213 : c.a.editWord (x+88)) :
    ∃ u, Segment rights c.base t (eraseLastEvents c x) u ∧ At c s u (c.base+1048) ∧
      (view u.mem) = ((((view t.mem).write64 (x+72) (0#64)).write64 (x+80) (0#64)).write64 (x+88) (0#64)) := by
  have image := loaded e h.frame
  have ok211 := (e.writes (x+72) (.inr fit211))
  let m211 := poke t.mem (x+72) (0#64)
  have fr211 : Same c s m211 := Same.writeAt e h.frame (.inr fit211) _
  have image211 := loaded e fr211
  have ok212 := (e.writes (x+80) (.inr fit212))
  let m212 := poke m211 (x+80) (0#64)
  have fr212 : Same c s m212 := Same.writeAt e fr211 (.inr fit212) _
  have image212 := loaded e fr212
  have ok213 := (e.writes (x+88) (.inr fit213))
  let m213 := poke m212 (x+88) (0#64)
  have fr213 : Same c s m213 := Same.writeAt e fr212 (.inr fit213) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m211,m212,m213] at image in4 in5 ok211 image211 ok212 image212 ok213
  let path : List (Fin 250) := [211, 212, 213]
  have run : Located c.base t path ∧ trace t path = (eraseLastEvents c x) ∧ (∀ o ∈ (eraseLastEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      eraseLastEvents,m211,m212,m213,
      h.ipAt,h.stack,h.live,image,in4,in5,ok211,image211,ok212,image212,ok213]
  let u := roll t path
  have raw : u.mem = m213 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      eraseLastEvents,m211,m212,m213,
      h.ipAt,h.stack,h.live,image,in4,in5,ok211,image211,ok212,image212,ok213]
  have mem : (view u.mem) = ((((view t.mem).write64 (x+72) (0#64)).write64 (x+80) (0#64)).write64 (x+88) (0#64)) := by
    rw [raw]
    simp only [m211,m212,m213,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit213 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+80) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit212 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit211 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr213,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      eraseLastEvents,m211,m212,m213,
      h.ipAt,h.stack,h.live,image,in4,in5,ok211,image211,ok212,image212,ok213]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      eraseLastEvents,m211,m212,m213,
      h.ipAt,h.stack,h.live,image,in4,in5,ok211,image211,ok212,image212,ok213] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      eraseLastEvents,m211,m212,m213,
      h.ipAt,h.stack,h.live,image,in4,in5,ok211,image211,ok212,image212,ok213]


theorem updateCount (e : Boundary rights c s)
    (h : At c s t (c.base+1048))
    (val207 : (view t.mem).read64 (c.frame+496) = x)
    (fit216 : c.a.editWord (c.a.actions+16)) :
    ∃ u, Segment rights c.base t (updateCountEvents c) u ∧ At c s u (c.base+1065) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.actions+16) (x)) := by
  have image := loaded e h.frame
  have ok214 := (e.reads (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have get214 : peek t.mem (c.frame+32) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  have ok215 := (e.reads (c.frame+496) (.inl ⟨496,by decide,by decide,by decide,rfl⟩))
  have get215 : peek t.mem (c.frame+496) = x := by
    rw [readView]
    exact val207
  have ok216 := (e.writes (c.a.actions+16) (.inr fit216))
  let m216 := poke t.mem (c.a.actions+16) (x)
  have fr216 : Same c s m216 := Same.writeAt e h.frame (.inr fit216) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m216] at image ok214 get214 ok215 get215 ok216
  let path : List (Fin 250) := [214, 215, 216]
  have run : Located c.base t path ∧ trace t path = (updateCountEvents c) ∧ (∀ o ∈ (updateCountEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      updateCountEvents,m216,
      h.ipAt,h.stack,h.live,image,ok214,get214,ok215,get215,ok216]
  let u := roll t path
  have raw : u.mem = m216 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      updateCountEvents,m216,
      h.ipAt,h.stack,h.live,image,ok214,get214,ok215,get215,ok216]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.actions+16) (x)) := by
    rw [raw]
    simp only [m216,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.actions+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit216 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr216,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      updateCountEvents,m216,
      h.ipAt,h.stack,h.live,image,ok214,get214,ok215,get215,ok216]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      updateCountEvents,m216,
      h.ipAt,h.stack,h.live,image,ok214,get214,ok215,get215,ok216] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      updateCountEvents,m216,
      h.ipAt,h.stack,h.live,image,ok214,get214,ok215,get215,ok216]


end Libp2p.RpcMsg.X86_64
