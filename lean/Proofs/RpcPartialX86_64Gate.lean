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


theorem getConfig (e : Boundary rights c s)
    (h : At c s t (c.base+27))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (fit5 : c.a.readWord (c.a.state+1216))
    (val4 : (view t.mem).read64 (c.a.state+1216) = c.a.q.enabled) :
    ∃ u, Segment rights c.base t (getConfigEvents c) u ∧ At c s u (c.base+34) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.r8 = c.a.q.enabled := by
  have image := loaded e h.frame
  have ok5 := (e.reads (c.a.state+1216) (.inr (.inl fit5)))
  have get5 : peek t.mem (c.a.state+1216) = c.a.q.enabled := by
    rw [readView]
    exact val4
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1 ok5 get5
  let path : List (Fin 205) := [5]
  have run : Located c.base t path ∧ trace t path = (getConfigEvents c) ∧ (∀ o ∈ (getConfigEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5]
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
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5]


theorem peerAddress (e : Boundary rights c s)
    (h : At c s t (c.base+44))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (fit8 : c.a.readWord (c.a.input))
    (val6 : (view t.mem).read64 (c.a.input) = word c.a.q.peer)
    (fit9 : c.a.readWord (c.a.state+1328))
    (val7 : (view t.mem).read64 (c.a.state+1328) = word c.a.q.peers) :
    ∃ u, Segment rights c.base t (peerAddressEvents c) u ∧ At c s u (c.base+74) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rsi = c.a.input ∧
      u.regs.r8 = ((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64))) ∧
      u.regs.r9 = word c.a.q.peer := by
  have image := loaded e h.frame
  have ok8 := (e.reads (c.a.input) (.inr (.inl fit8)))
  have get8 : peek t.mem (c.a.input) = word c.a.q.peer := by
    rw [readView]
    exact val6
  have ok9 := (e.reads (c.a.state+1328) (.inr (.inl fit9)))
  have get9 : peek t.mem (c.a.state+1328) = word c.a.q.peers := by
    rw [readView]
    exact val7
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1 ok8 get8 ok9 get9
  let path : List (Fin 205) := [8, 9, 10, 11, 12, 13, 14]
  have run : Located c.base t path ∧ trace t path = (peerAddressEvents c) ∧ (∀ o ∈ (peerAddressEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok8,get8,ok9,get9]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok8,get8,ok9,get9]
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
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok8,get8,ok9,get9]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok8,get8,ok9,get9] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok8,get8,ok9,get9]


theorem peerMask (e : Boundary rights c s)
    (h : At c s t (c.base+74))
    (in1 : t.regs.rsi = c.a.input)
    (in4 : t.regs.r8 = c.a.peer)
    (in5 : t.regs.r9 = word c.a.q.peer)
    (fit15 : c.a.readWord (c.a.peer+72))
    (val13 : (view t.mem).read64 (c.a.peer+72) = c.a.q.capability) :
    ∃ u, Segment rights c.base t (peerMaskEvents c) u ∧ At c s u (c.base+82) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rsi = c.a.input ∧
      u.regs.r8 = c.a.peer ∧
      u.regs.r9 = word c.a.q.peer ∧
      u.regs.r11 = (c.a.q.capability &&& 64) := by
  have image := loaded e h.frame
  have ok15 := (e.reads (c.a.peer+72) (.inr (.inl fit15)))
  have get15 : peek t.mem (c.a.peer+72) = c.a.q.capability := by
    rw [readView]
    exact val13
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in1 in4 in5 ok15 get15
  let path : List (Fin 205) := [15, 16]
  have run : Located c.base t path ∧ trace t path = (peerMaskEvents c) ∧ (∀ o ∈ (peerMaskEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok15,get15]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok15,get15]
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
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok15,get15]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok15,get15] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok15,get15]


theorem rememberPeer (e : Boundary rights c s)
    (h : At c s t (c.base+92))
    (in1 : t.regs.rsi = c.a.input)
    (in4 : t.regs.r8 = c.a.peer)
    (in5 : t.regs.r9 = word c.a.q.peer)
    (fit19 : c.a.readWord (c.a.peer))
    (val16 : (view t.mem).read64 (c.a.peer) = c.a.q.generation)
    (fit23 : c.a.readWord (c.a.input+8))
    (val20 : (view t.mem).read64 (c.a.input+8) = word c.a.q.offset)
    (fit25 : c.a.readWord (c.a.input+16))
    (val22 : (view t.mem).read64 (c.a.input+16) = word c.a.q.bytes.length) :
    ∃ u, Segment rights c.base t (rememberPeerEvents c) u ∧ At c s u (c.base+125) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
  have image := loaded e h.frame
  have ok19 := (e.reads (c.a.peer) (.inr (.inl fit19)))
  have get19 : peek t.mem (c.a.peer) = c.a.q.generation := by
    rw [readView]
    exact val16
  have ok22 := (e.writes (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  let m22 := poke t.mem (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))
  have fr22 : Same c s m22 := Same.writeAt e h.frame (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have image22 := loaded e fr22
  have ok23 := (e.reads (c.a.input+8) (.inr (.inl fit23)))
  have get23 : peek m22 (c.a.input+8) = word c.a.q.offset := by
    rw [readView]
    simp only [m22,writeView]
    rw [Unchanged.whole (p:=c.a.input+8) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit23 hy)))]
    exact val20
  have ok24 := (e.writes (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  let m24 := poke m22 (c.frame+56) (word c.a.q.offset)
  have fr24 : Same c s m24 := Same.writeAt e fr22 (.inl ⟨56,by decide,by decide,by decide,rfl⟩) _
  have image24 := loaded e fr24
  have ok25 := (e.reads (c.a.input+16) (.inr (.inl fit25)))
  have get25 : peek m24 (c.a.input+16) = word c.a.q.bytes.length := by
    rw [readView]
    simp only [m22,m24,writeView]
    rw [Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨56,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit25 hy))), Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit25 hy)))]
    exact val22
  have ok26 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m26 := poke m24 (c.frame+64) (word c.a.q.bytes.length)
  have fr26 : Same c s m26 := Same.writeAt e fr24 (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m22,m24,m26] at image in1 in4 in5 ok19 get19 ok22 image22 ok23 get23 ok24 image24 ok25 get25 ok26
  let path : List (Fin 205) := [19, 20, 21, 22, 23, 24, 25, 26]
  have run : Located c.base t path ∧ trace t path = (rememberPeerEvents c) ∧ (∀ o ∈ (rememberPeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m22,m24,m26,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok19,get19,ok22,image22,ok23,get23,ok24,image24,ok25,get25,ok26]
  let u := roll t path
  have raw : u.mem = m26 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m22,m24,m26,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok19,get19,ok22,image22,ok23,get23,ok24,image24,ok25,get25,ok26]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
    rw [raw]
    simp only [m22,m24,m26,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))) 56 (by decide) (by decide) (by decide) (word c.a.q.offset)) 64 (by decide) (by decide) (by decide) (word c.a.q.bytes.length))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr26,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m22,m24,m26,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok19,get19,ok22,image22,ok23,get23,ok24,image24,ok25,get25,ok26]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m22,m24,m26,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok19,get19,ok22,image22,ok23,get23,ok24,image24,ok25,get25,ok26] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m22,m24,m26,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok19,get19,ok22,image22,ok23,get23,ok24,image24,ok25,get25,ok26]


end Libp2p.RpcPartial.X86_64
