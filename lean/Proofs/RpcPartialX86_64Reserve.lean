import Models.RpcPartialX86_64Events
import Proofs.RpcPartialX86_64Scratch

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem actionArgs (e : Boundary rights c s)
    (h : At c s t (c.base+741))
    (fit148 : c.a.readWord (c.a.actions+8))
    (val139 : (view t.mem).read64 (c.a.actions+8) = word c.a.q.first)
    (fit149 : c.a.readWord (c.a.actions+16))
    (val140 : (view t.mem).read64 (c.a.actions+16) = word c.a.q.count)
    (val144 : (view t.mem).read64 (c.frame+128) = x) :
    ∃ u, Segment rights c.base t (actionArgsEvents c) u ∧ At c s u (c.base+815) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+488) (((word c.a.q.first + word c.a.q.count) + c.a.actions))).write64 (c.frame+472) (((x + 95) &&& (-8)))).write64 (c.frame+480) ((20#64))) ∧
      u.regs.rdi = c.a.actions ∧
      u.regs.rsi = c.frame+472 := by
  have image := loaded e h.frame
  have ok147 := (e.reads (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have get147 : peek t.mem (c.frame+32) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  have ok148 := (e.reads (c.a.actions+8) (.inr (.inl fit148)))
  have get148 : peek t.mem (c.a.actions+8) = word c.a.q.first := by
    rw [readView]
    exact val139
  have ok149 := (e.reads (c.a.actions+16) (.inr (.inl fit149)))
  have get149 : peek t.mem (c.a.actions+16) = word c.a.q.count := by
    rw [readView]
    exact val140
  have ok152 := (e.writes (c.frame+488) (.inl ⟨488,by decide,by decide,by decide,rfl⟩))
  let m152 := poke t.mem (c.frame+488) (((word c.a.q.first + word c.a.q.count) + c.a.actions))
  have fr152 : Same c s m152 := Same.writeAt e h.frame (.inl ⟨488,by decide,by decide,by decide,rfl⟩) _
  have image152 := loaded e fr152
  have ok153 := (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get153 : peek m152 (c.frame+128) = x := by
    rw [readView]
    simp only [m152,writeView]
    rw [savedWord e _ (c.frame+488) (c.frame+128) _ ⟨488,by decide,by decide,by decide,rfl⟩ ⟨128,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val144
  have ok156 := (e.writes (c.frame+472) (.inl ⟨472,by decide,by decide,by decide,rfl⟩))
  let m156 := poke m152 (c.frame+472) (((x + 95) &&& (-8)))
  have fr156 : Same c s m156 := Same.writeAt e fr152 (.inl ⟨472,by decide,by decide,by decide,rfl⟩) _
  have image156 := loaded e fr156
  have ok158 := (e.writes (c.frame+480) (.inl ⟨480,by decide,by decide,by decide,rfl⟩))
  let m158 := poke m156 (c.frame+480) ((20#64))
  have fr158 : Same c s m158 := Same.writeAt e fr156 (.inl ⟨480,by decide,by decide,by decide,rfl⟩) _
  have image158 := loaded e fr158
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m152,m156,m158] at image ok147 get147 ok148 get148 ok149 get149 ok152 image152 ok153 get153 ok156 image156 ok158 image158
  let path : List (Fin 205) := [147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]
  have run : Located c.base t path ∧ trace t path = (actionArgsEvents c) ∧ (∀ o ∈ (actionArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionArgsEvents,m152,m156,m158,
      h.ipAt,h.stack,h.live,image,ok147,get147,ok148,get148,ok149,get149,ok152,image152,ok153,get153,ok156,image156,ok158,image158]
  let u := roll t path
  have raw : u.mem = m158 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionArgsEvents,m152,m156,m158,
      h.ipAt,h.stack,h.live,image,ok147,get147,ok148,get148,ok149,get149,ok152,image152,ok153,get153,ok156,image156,ok158,image158]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+488) (((word c.a.q.first + word c.a.q.count) + c.a.actions))).write64 (c.frame+472) (((x + 95) &&& (-8)))).write64 (c.frame+480) ((20#64))) := by
    rw [raw]
    simp only [m152,m156,m158,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 488 (by decide) (by decide) (by decide) (((word c.a.q.first + word c.a.q.count) + c.a.actions))) 472 (by decide) (by decide) (by decide) (((x + 95) &&& (-8)))) 480 (by decide) (by decide) (by decide) ((20#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr158,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionArgsEvents,m152,m156,m158,
      h.ipAt,h.stack,h.live,image,ok147,get147,ok148,get148,ok149,get149,ok152,image152,ok153,get153,ok156,image156,ok158,image158]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionArgsEvents,m152,m156,m158,
      h.ipAt,h.stack,h.live,image,ok147,get147,ok148,get148,ok149,get149,ok152,image152,ok153,get153,ok156,image156,ok158,image158] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      actionArgsEvents,m152,m156,m158,
      h.ipAt,h.stack,h.live,image,ok147,get147,ok148,get148,ok149,get149,ok152,image152,ok153,get153,ok156,image156,ok158,image158]


theorem firstWords (e : Boundary rights c s)
    (h : At c s t (c.base+830))
    (val153 : (view t.mem).read64 (c.frame+488) = c.a.dest)
    (val154 : (view t.mem).read64 (c.frame+48) = x)
    (fit165 : c.a.editWord (c.a.dest+16))
    (val156 : (view t.mem).read64 (c.frame+136) = y)
    (fit167 : c.a.editWord (c.a.dest+24))
    (val158 : (view t.mem).read64 (c.frame+128) = v)
    (fit169 : c.a.editWord (c.a.dest+32)) :
    ∃ u, Segment rights c.base t (firstWordsEvents c) u ∧ At c s u (c.base+871) ∧
      (view u.mem) = ((((view t.mem).write64 (c.a.dest+16) (x)).write64 (c.a.dest+24) (y)).write64 (c.a.dest+32) (v)) ∧
      u.regs.r8 = c.a.dest := by
  have image := loaded e h.frame
  have ok163 := (e.reads (c.frame+488) (.inl ⟨488,by decide,by decide,by decide,rfl⟩))
  have get163 : peek t.mem (c.frame+488) = c.a.dest := by
    rw [readView]
    exact val153
  have ok164 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get164 : peek t.mem (c.frame+48) = x := by
    rw [readView]
    exact val154
  have ok165 := (e.writes (c.a.dest+16) (.inr fit165))
  let m165 := poke t.mem (c.a.dest+16) (x)
  have fr165 : Same c s m165 := Same.writeAt e h.frame (.inr fit165) _
  have image165 := loaded e fr165
  have ok166 := (e.reads (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  have get166 : peek m165 (c.frame+136) = y := by
    rw [readView]
    simp only [m165,writeView]
    rw [Unchanged.whole (p:=c.frame+136) (keepStore _ _ (p:=c.a.dest+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit165 y hx))))]
    exact val156
  have ok167 := (e.writes (c.a.dest+24) (.inr fit167))
  let m167 := poke m165 (c.a.dest+24) (y)
  have fr167 : Same c s m167 := Same.writeAt e fr165 (.inr fit167) _
  have image167 := loaded e fr167
  have ok168 := (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get168 : peek m167 (c.frame+128) = v := by
    rw [readView]
    simp only [m165,m167,writeView]
    rw [Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=c.a.dest+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit167 y hx)))), Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=c.a.dest+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit165 y hx))))]
    exact val158
  have ok169 := (e.writes (c.a.dest+32) (.inr fit169))
  let m169 := poke m167 (c.a.dest+32) (v)
  have fr169 : Same c s m169 := Same.writeAt e fr167 (.inr fit169) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m165,m167,m169] at image ok163 get163 ok164 get164 ok165 image165 ok166 get166 ok167 image167 ok168 get168 ok169
  let path : List (Fin 205) := [163, 164, 165, 166, 167, 168, 169]
  have run : Located c.base t path ∧ trace t path = (firstWordsEvents c) ∧ (∀ o ∈ (firstWordsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      firstWordsEvents,m165,m167,m169,
      h.ipAt,h.stack,h.live,image,ok163,get163,ok164,get164,ok165,image165,ok166,get166,ok167,image167,ok168,get168,ok169]
  let u := roll t path
  have raw : u.mem = m169 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      firstWordsEvents,m165,m167,m169,
      h.ipAt,h.stack,h.live,image,ok163,get163,ok164,get164,ok165,image165,ok166,get166,ok167,image167,ok168,get168,ok169]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.a.dest+16) (x)).write64 (c.a.dest+24) (y)).write64 (c.a.dest+32) (v)) := by
    rw [raw]
    simp only [m165,m167,m169,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit169 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit167 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit165 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr169,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      firstWordsEvents,m165,m167,m169,
      h.ipAt,h.stack,h.live,image,ok163,get163,ok164,get164,ok165,image165,ok166,get166,ok167,image167,ok168,get168,ok169]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      firstWordsEvents,m165,m167,m169,
      h.ipAt,h.stack,h.live,image,ok163,get163,ok164,get164,ok165,image165,ok166,get166,ok167,image167,ok168,get168,ok169] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      firstWordsEvents,m165,m167,m169,
      h.ipAt,h.stack,h.live,image,ok163,get163,ok164,get164,ok165,image165,ok166,get166,ok167,image167,ok168,get168,ok169]


theorem groupWords (e : Boundary rights c s)
    (h : At c s t (c.base+871))
    (in4 : t.regs.r8 = c.a.dest)
    (val160 : (view t.mem).read64 (c.frame+72) = x)
    (fit171 : c.a.editWord (c.a.dest+40))
    (val162 : (view t.mem).read64 (c.frame+80) = y)
    (fit173 : c.a.editWord (c.a.dest+48))
    (val164 : (view t.mem).read64 (c.frame+112) = v)
    (fit175 : c.a.editWord (c.a.dest+64)) :
    ∃ u, Segment rights c.base t (groupWordsEvents c) u ∧ At c s u (c.base+898) ∧
      (view u.mem) = ((((view t.mem).write64 (c.a.dest+40) (x)).write64 (c.a.dest+48) (y)).write64 (c.a.dest+64) (v)) ∧
      u.regs.r8 = c.a.dest ∧
      u.regs.r10 = v := by
  have image := loaded e h.frame
  have ok170 := (e.reads (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  have get170 : peek t.mem (c.frame+72) = x := by
    rw [readView]
    exact val160
  have ok171 := (e.writes (c.a.dest+40) (.inr fit171))
  let m171 := poke t.mem (c.a.dest+40) (x)
  have fr171 : Same c s m171 := Same.writeAt e h.frame (.inr fit171) _
  have image171 := loaded e fr171
  have ok172 := (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get172 : peek m171 (c.frame+80) = y := by
    rw [readView]
    simp only [m171,writeView]
    rw [Unchanged.whole (p:=c.frame+80) (keepStore _ _ (p:=c.a.dest+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨80,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit171 y hx))))]
    exact val162
  have ok173 := (e.writes (c.a.dest+48) (.inr fit173))
  let m173 := poke m171 (c.a.dest+48) (y)
  have fr173 : Same c s m173 := Same.writeAt e fr171 (.inr fit173) _
  have image173 := loaded e fr173
  have ok174 := (e.reads (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  have get174 : peek m173 (c.frame+112) = v := by
    rw [readView]
    simp only [m171,m173,writeView]
    rw [Unchanged.whole (p:=c.frame+112) (keepStore _ _ (p:=c.a.dest+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨112,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit173 y hx)))), Unchanged.whole (p:=c.frame+112) (keepStore _ _ (p:=c.a.dest+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨112,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit171 y hx))))]
    exact val164
  have ok175 := (e.writes (c.a.dest+64) (.inr fit175))
  let m175 := poke m173 (c.a.dest+64) (v)
  have fr175 : Same c s m175 := Same.writeAt e fr173 (.inr fit175) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m171,m173,m175] at image in4 ok170 get170 ok171 image171 ok172 get172 ok173 image173 ok174 get174 ok175
  let path : List (Fin 205) := [170, 171, 172, 173, 174, 175]
  have run : Located c.base t path ∧ trace t path = (groupWordsEvents c) ∧ (∀ o ∈ (groupWordsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      groupWordsEvents,m171,m173,m175,
      h.ipAt,h.stack,h.live,image,in4,ok170,get170,ok171,image171,ok172,get172,ok173,image173,ok174,get174,ok175]
  let u := roll t path
  have raw : u.mem = m175 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      groupWordsEvents,m171,m173,m175,
      h.ipAt,h.stack,h.live,image,in4,ok170,get170,ok171,image171,ok172,get172,ok173,image173,ok174,get174,ok175]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.a.dest+40) (x)).write64 (c.a.dest+48) (y)).write64 (c.a.dest+64) (v)) := by
    rw [raw]
    simp only [m171,m173,m175,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+64) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit175 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit173 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit171 y hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr175,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      groupWordsEvents,m171,m173,m175,
      h.ipAt,h.stack,h.live,image,in4,ok170,get170,ok171,image171,ok172,get172,ok173,image173,ok174,get174,ok175]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      groupWordsEvents,m171,m173,m175,
      h.ipAt,h.stack,h.live,image,in4,ok170,get170,ok171,image171,ok172,get172,ok173,image173,ok174,get174,ok175] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      groupWordsEvents,m171,m173,m175,
      h.ipAt,h.stack,h.live,image,in4,ok170,get170,ok171,image171,ok172,get172,ok173,image173,ok174,get174,ok175]


end Libp2p.RpcPartial.X86_64
