import Models.RpcMsgX86_64Events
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


theorem peerAddress (e : Boundary rights c s)
    (h : At c s t (c.base+27))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (fit5 : c.a.readWord (c.a.input))
    (val4 : (view t.mem).read64 (c.a.input) = word c.a.q.peer)
    (fit6 : c.a.readWord (c.a.state+1328))
    (val5 : (view t.mem).read64 (c.a.state+1328) = word c.a.q.peers) :
    ∃ u, Segment rights c.base t (peerAddressEvents c) u ∧ At c s u (c.base+57) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rsi = c.a.input ∧
      u.regs.r8 = ((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64))) ∧
      u.regs.r9 = word c.a.q.peer := by
  have image := loaded e h.frame
  have ok5 := (e.reads (c.a.input) (.inr (.inl fit5)))
  have get5 : peek t.mem (c.a.input) = word c.a.q.peer := by
    rw [readView]
    exact val4
  have ok6 := (e.reads (c.a.state+1328) (.inr (.inl fit6)))
  have get6 : peek t.mem (c.a.state+1328) = word c.a.q.peers := by
    rw [readView]
    exact val5
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1 ok5 get5 ok6 get6
  let path : List (Fin 250) := [5, 6, 7, 8, 9, 10, 11]
  have run : Located c.base t path ∧ trace t path = (peerAddressEvents c) ∧ (∀ o ∈ (peerAddressEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,get6]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,get6]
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
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,get6]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,get6] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,get6]


theorem rememberPeer (e : Boundary rights c s)
    (h : At c s t (c.base+57))
    (in1 : t.regs.rsi = c.a.input)
    (in4 : t.regs.r8 = c.a.peer)
    (in5 : t.regs.r9 = word c.a.q.peer)
    (fit12 : c.a.readWord (c.a.peer))
    (val11 : (view t.mem).read64 (c.a.peer) = c.a.q.generation)
    (fit16 : c.a.readWord (c.a.input+8))
    (val15 : (view t.mem).read64 (c.a.input+8) = word c.a.q.offset)
    (fit18 : c.a.readWord (c.a.input+16))
    (val17 : (view t.mem).read64 (c.a.input+16) = word c.a.q.bytes.length) :
    ∃ u, Segment rights c.base t (rememberPeerEvents c) u ∧ At c s u (c.base+90) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
  have image := loaded e h.frame
  have ok12 := (e.reads (c.a.peer) (.inr (.inl fit12)))
  have get12 : peek t.mem (c.a.peer) = c.a.q.generation := by
    rw [readView]
    exact val11
  have ok15 := (e.writes (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  let m15 := poke t.mem (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))
  have fr15 : Same c s m15 := Same.writeAt e h.frame (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have image15 := loaded e fr15
  have ok16 := (e.reads (c.a.input+8) (.inr (.inl fit16)))
  have get16 : peek m15 (c.a.input+8) = word c.a.q.offset := by
    rw [readView]
    simp only [m15,writeView]
    rw [Unchanged.whole (p:=c.a.input+8) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit16 hy)))]
    exact val15
  have ok17 := (e.writes (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  let m17 := poke m15 (c.frame+56) (word c.a.q.offset)
  have fr17 : Same c s m17 := Same.writeAt e fr15 (.inl ⟨56,by decide,by decide,by decide,rfl⟩) _
  have image17 := loaded e fr17
  have ok18 := (e.reads (c.a.input+16) (.inr (.inl fit18)))
  have get18 : peek m17 (c.a.input+16) = word c.a.q.bytes.length := by
    rw [readView]
    simp only [m15,m17,writeView]
    rw [Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨56,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit18 hy))), Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit18 hy)))]
    exact val17
  have ok19 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m19 := poke m17 (c.frame+64) (word c.a.q.bytes.length)
  have fr19 : Same c s m19 := Same.writeAt e fr17 (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m15,m17,m19] at image in1 in4 in5 ok12 get12 ok15 image15 ok16 get16 ok17 image17 ok18 get18 ok19
  let path : List (Fin 250) := [12, 13, 14, 15, 16, 17, 18, 19]
  have run : Located c.base t path ∧ trace t path = (rememberPeerEvents c) ∧ (∀ o ∈ (rememberPeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m15,m17,m19,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok12,get12,ok15,image15,ok16,get16,ok17,image17,ok18,get18,ok19]
  let u := roll t path
  have raw : u.mem = m19 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m15,m17,m19,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok12,get12,ok15,image15,ok16,get16,ok17,image17,ok18,get18,ok19]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
    rw [raw]
    simp only [m15,m17,m19,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))) 56 (by decide) (by decide) (by decide) (word c.a.q.offset)) 64 (by decide) (by decide) (by decide) (word c.a.q.bytes.length))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr19,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m15,m17,m19,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok12,get12,ok15,image15,ok16,get16,ok17,image17,ok18,get18,ok19]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m15,m17,m19,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok12,get12,ok15,image15,ok16,get16,ok17,image17,ok18,get18,ok19] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      rememberPeerEvents,m15,m17,m19,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,ok12,get12,ok15,image15,ok16,get16,ok17,image17,ok18,get18,ok19]


theorem emptyFields (e : Boundary rights c s)
    (h : At c s t (c.base+90)) :
    ∃ u, Segment rights c.base t (emptyFieldsEvents c) u ∧ At c s u (c.base+125) ∧
      (view u.mem) = ((((((view t.mem).write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))) := by
  have image := loaded e h.frame
  have ok21 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m21 := poke t.mem (c.frame+72) ((0#64))
  have fr21 : Same c s m21 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image21 := loaded e fr21
  have ok22 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m22 := poke m21 (c.frame+80) ((0#64))
  have fr22 : Same c s m22 := Same.writeAt e fr21 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  have image22 := loaded e fr22
  have ok23 := (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m23 := poke m22 (c.frame+88) ((0#64))
  have fr23 : Same c s m23 := Same.writeAt e fr22 (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image23 := loaded e fr23
  have ok24 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m24 := poke m23 (c.frame+120) ((0#64))
  have fr24 : Same c s m24 := Same.writeAt e fr23 (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image24 := loaded e fr24
  have ok25 := (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m25 := poke m24 (c.frame+128) ((0#64))
  have fr25 : Same c s m25 := Same.writeAt e fr24 (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m21,m22,m23,m24,m25] at image ok21 image21 ok22 image22 ok23 image23 ok24 image24 ok25
  let path : List (Fin 250) := [20, 21, 22, 23, 24, 25]
  have run : Located c.base t path ∧ trace t path = (emptyFieldsEvents c) ∧ (∀ o ∈ (emptyFieldsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyFieldsEvents,m21,m22,m23,m24,m25,
      h.ipAt,h.stack,h.live,image,ok21,image21,ok22,image22,ok23,image23,ok24,image24,ok25]
  let u := roll t path
  have raw : u.mem = m25 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyFieldsEvents,m21,m22,m23,m24,m25,
      h.ipAt,h.stack,h.live,image,ok21,image21,ok22,image22,ok23,image23,ok24,image24,ok25]
  have mem : (view u.mem) = ((((((view t.mem).write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))) := by
    rw [raw]
    simp only [m21,m22,m23,m24,m25,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) ((0#64))) 80 (by decide) (by decide) (by decide) ((0#64))) 88 (by decide) (by decide) (by decide) ((0#64))) 120 (by decide) (by decide) (by decide) ((0#64))) 128 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr25,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyFieldsEvents,m21,m22,m23,m24,m25,
      h.ipAt,h.stack,h.live,image,ok21,image21,ok22,image22,ok23,image23,ok24,image24,ok25]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyFieldsEvents,m21,m22,m23,m24,m25,
      h.ipAt,h.stack,h.live,image,ok21,image21,ok22,image22,ok23,image23,ok24,image24,ok25] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyFieldsEvents,m21,m22,m23,m24,m25,
      h.ipAt,h.stack,h.live,image,ok21,image21,ok22,image22,ok23,image23,ok24,image24,ok25]


end Libp2p.RpcMsg.X86_64
