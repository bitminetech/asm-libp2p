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


theorem readBit (e : Boundary rights c s)
    (h : At c s t (c.base+789))
    (val147 : (view t.mem).read64 (c.frame+72) = x) :
    ∃ u, Segment rights c.base t (readBitEvents c) u ∧ At c s u (c.base+794) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r10 = x := by
  have image := loaded e h.frame
  have ok158 := (e.reads (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  have get158 : peek t.mem (c.frame+72) = x := by
    rw [readView]
    exact val147
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok158 get158
  let path : List (Fin 239) := [158]
  have run : Located c.base t path ∧ trace t path = (readBitEvents c) ∧ (∀ o ∈ (readBitEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readBitEvents,
      h.ipAt,h.stack,h.live,image,ok158,get158]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readBitEvents,
      h.ipAt,h.stack,h.live,image,ok158,get158]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readBitEvents,
      h.ipAt,h.stack,h.live,image,ok158,get158]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readBitEvents,
      h.ipAt,h.stack,h.live,image,ok158,get158] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readBitEvents,
      h.ipAt,h.stack,h.live,image,ok158,get158]


theorem readIndex (e : Boundary rights c s)
    (h : At c s t (c.base+804))
    (val149 : (view t.mem).read64 (c.frame+464) = x) :
    ∃ u, Segment rights c.base t (readIndexEvents c) u ∧ At c s u (c.base+812) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r10 = x := by
  have image := loaded e h.frame
  have ok161 := (e.reads (c.frame+464) (.inl ⟨464,by decide,by decide,by decide,rfl⟩))
  have get161 : peek t.mem (c.frame+464) = x := by
    rw [readView]
    exact val149
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok161 get161
  let path : List (Fin 239) := [161]
  have run : Located c.base t path ∧ trace t path = (readIndexEvents c) ∧ (∀ o ∈ (readIndexEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readIndexEvents,
      h.ipAt,h.stack,h.live,image,ok161,get161]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readIndexEvents,
      h.ipAt,h.stack,h.live,image,ok161,get161]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readIndexEvents,
      h.ipAt,h.stack,h.live,image,ok161,get161]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readIndexEvents,
      h.ipAt,h.stack,h.live,image,ok161,get161] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readIndexEvents,
      h.ipAt,h.stack,h.live,image,ok161,get161]


theorem initRow (e : Boundary rights c s)
    (h : At c s t (c.base+822))
    (val151 : (view t.mem).read64 (c.frame+104) = x)
    (fit166 : c.a.editWord (x))
    (fit168 : c.a.editWord (x+8))
    (val156 : (view t.mem).read64 (c.frame+128) = y)
    (fit170 : c.a.editWord (x+16))
    (val158 : (view t.mem).read64 (c.frame+200) = v)
    (fit172 : c.a.editWord (x+24)) :
    ∃ u, Segment rights c.base t (initRowEvents c x) u ∧ At c s u (c.base+872) ∧
      (view u.mem) = (((((view t.mem).write64 (x) ((1#64))).write64 (x+8) ((0#64))).write64 (x+16) (y)).write64 (x+24) (v)) ∧
      u.regs.r8 = x ∧
      u.regs.r11 = (0#64) := by
  have image := loaded e h.frame
  have ok164 := (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get164 : peek t.mem (c.frame+104) = x := by
    rw [readView]
    exact val151
  have ok166 := (e.writes (x) (.inr fit166))
  let m166 := poke t.mem (x) ((1#64))
  have fr166 : Same c s m166 := Same.writeAt e h.frame (.inr fit166) _
  have image166 := loaded e fr166
  have ok168 := (e.writes (x+8) (.inr fit168))
  let m168 := poke m166 (x+8) ((0#64))
  have fr168 : Same c s m168 := Same.writeAt e fr166 (.inr fit168) _
  have image168 := loaded e fr168
  have ok169 := (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get169 : peek m168 (c.frame+128) = y := by
    rw [readView]
    simp only [m166,m168,writeView]
    rw [Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit168 y hx)))), Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit166 y hx))))]
    exact val156
  have ok170 := (e.writes (x+16) (.inr fit170))
  let m170 := poke m168 (x+16) (y)
  have fr170 : Same c s m170 := Same.writeAt e fr168 (.inr fit170) _
  have image170 := loaded e fr170
  have ok171 := (e.reads (c.frame+200) (.inl ⟨200,by decide,by decide,by decide,rfl⟩))
  have get171 : peek m170 (c.frame+200) = v := by
    rw [readView]
    simp only [m166,m168,m170,writeView]
    rw [Unchanged.whole (p:=c.frame+200) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit170 y hx)))), Unchanged.whole (p:=c.frame+200) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit168 y hx)))), Unchanged.whole (p:=c.frame+200) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit166 y hx))))]
    exact val158
  have ok172 := (e.writes (x+24) (.inr fit172))
  let m172 := poke m170 (x+24) (v)
  have fr172 : Same c s m172 := Same.writeAt e fr170 (.inr fit172) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m166,m168,m170,m172] at image ok164 get164 ok166 image166 ok168 image168 ok169 get169 ok170 image170 ok171 get171 ok172
  let path : List (Fin 239) := [164, 165, 166, 167, 168, 169, 170, 171, 172]
  have run : Located c.base t path ∧ trace t path = (initRowEvents c x) ∧ (∀ o ∈ (initRowEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      initRowEvents,m166,m168,m170,m172,
      h.ipAt,h.stack,h.live,image,ok164,get164,ok166,image166,ok168,image168,ok169,get169,ok170,image170,ok171,get171,ok172]
  let u := roll t path
  have raw : u.mem = m172 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      initRowEvents,m166,m168,m170,m172,
      h.ipAt,h.stack,h.live,image,ok164,get164,ok166,image166,ok168,image168,ok169,get169,ok170,image170,ok171,get171,ok172]
  have mem : (view u.mem) = (((((view t.mem).write64 (x) ((1#64))).write64 (x+8) ((0#64))).write64 (x+16) (y)).write64 (x+24) (v)) := by
    rw [raw]
    simp only [m166,m168,m170,m172,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit172 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit170 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit168 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit166 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr172,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      initRowEvents,m166,m168,m170,m172,
      h.ipAt,h.stack,h.live,image,ok164,get164,ok166,image166,ok168,image168,ok169,get169,ok170,image170,ok171,get171,ok172]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      initRowEvents,m166,m168,m170,m172,
      h.ipAt,h.stack,h.live,image,ok164,get164,ok166,image166,ok168,image168,ok169,get169,ok170,image170,ok171,get171,ok172] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      initRowEvents,m166,m168,m170,m172,
      h.ipAt,h.stack,h.live,image,ok164,get164,ok166,image166,ok168,image168,ok169,get169,ok170,image170,ok171,get171,ok172]


theorem startClear (e : Boundary rights c s)
    (h : At c s t (c.base+872))
    (in4 : t.regs.r8 = x)
    (in7 : t.regs.r11 = y) :
    ∃ u, Segment rights c.base t (startClearEvents c) u ∧ At c s u (c.base+886) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x ∧
      u.regs.r9 = (x + 32) ∧
      u.regs.r10 = (53#64) ∧
      u.regs.r11 = y := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 in7
  let path : List (Fin 239) := [173, 174, 175]
  have run : Located c.base t path ∧ trace t path = (startClearEvents c) ∧ (∀ o ∈ (startClearEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startClearEvents,
      h.ipAt,h.stack,h.live,image,in4,in7]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startClearEvents,
      h.ipAt,h.stack,h.live,image,in4,in7]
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
      startClearEvents,
      h.ipAt,h.stack,h.live,image,in4,in7]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startClearEvents,
      h.ipAt,h.stack,h.live,image,in4,in7] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startClearEvents,
      h.ipAt,h.stack,h.live,image,in4,in7]


end Libp2p.RpcSub.X86_64
