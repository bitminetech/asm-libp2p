import Models.YamuxFrameX86_64Events
import Proofs.YamuxFrameX86_64Scratch

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem getKind (e : Boundary rights c s)
    (h : At c s t (c.base+881))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (fit32 : ∀ y, covers (c.a.row+32) 8 y → covers c.a.state c.a.extent y)
    (val174 : (view t.mem).read64 (c.a.row+32) = c.a.q.finish.kill.free.kind) :
    ∃ u, Segment rights c.base t (getKindEvents c) u ∧ At c s u (c.base+901) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+120) ((0#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row ∧
      u.regs.r10 = (c.a.q.finish.kill.free.kind - 1) := by
  have image := loaded e h.frame
  have ok181 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m181 := poke t.mem (c.frame+120) ((0#64))
  have fr181 : Same c s m181 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image181 := loaded e fr181
  have ok182 := (e.reads (c.a.row+32) (.inr (.inl (.stateWord fit32))))
  have get182 : peek m181 (c.a.row+32) = c.a.q.finish.kill.free.kind := by
    rw [readView]
    simp only [m181,writeView]
    rw [Unchanged.whole (p:=c.a.row+32) (keepStore _ _ (p:=c.frame+120) (fun y hx hy => e.stackApart y (e.slot _ ⟨120,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit32) hy)))]
    exact val174
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m181] at image in0 in3 ok181 image181 ok182 get182
  let path : List (Fin 262) := [180, 181, 182, 183]
  have run : Located c.base t path ∧ trace t path = (getKindEvents c) ∧ (∀ o ∈ (getKindEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getKindEvents,m181,
      h.ipAt,h.stack,h.live,image,in0,in3,ok181,image181,ok182,get182]
  let u := roll t path
  have raw : u.mem = m181 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getKindEvents,m181,
      h.ipAt,h.stack,h.live,image,in0,in3,ok181,image181,ok182,get182]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+120) ((0#64))) := by
    rw [raw]
    simp only [m181,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr181,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getKindEvents,m181,
      h.ipAt,h.stack,h.live,image,in0,in3,ok181,image181,ok182,get182]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getKindEvents,m181,
      h.ipAt,h.stack,h.live,image,in0,in3,ok181,image181,ok182,get182] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getKindEvents,m181,
      h.ipAt,h.stack,h.live,image,in0,in3,ok181,image181,ok182,get182]


theorem getPeer (e : Boundary rights c s)
    (h : At c s t (c.base+907))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (fit56 : ∀ y, covers (c.a.row+56) 8 y → covers c.a.state c.a.extent y)
    (val177 : (view t.mem).read64 (c.a.row+56) = c.a.q.finish.kill.free.peer) :
    ∃ u, Segment rights c.base t (getPeerEvents c) u ∧ At c s u (c.base+911) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r10 = c.a.q.finish.kill.free.peer := by
  have image := loaded e h.frame
  have ok186 := (e.reads (c.a.row+56) (.inr (.inl (.stateWord fit56))))
  have get186 : peek t.mem (c.a.row+56) = c.a.q.finish.kill.free.peer := by
    rw [readView]
    exact val177
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 ok186 get186
  let path : List (Fin 262) := [186]
  have run : Located c.base t path ∧ trace t path = (getPeerEvents c) ∧ (∀ o ∈ (getPeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok186,get186]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok186,get186]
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
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok186,get186]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok186,get186] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok186,get186]


theorem locatePeer (e : Boundary rights c s)
    (h : At c s t (c.base+917))
    (in0 : t.regs.rdi = c.a.state)
    (in6 : t.regs.r10 = c.a.q.finish.kill.free.peer)
    (fit1328 : ∀ y, covers (c.a.state+1328) 8 y → covers c.a.state c.a.extent y)
    (val181 : (view t.mem).read64 (c.a.state+1328) = word c.a.q.finish.kill.free.peers) :
    ∃ u, Segment rights c.base t (locatePeerEvents c) u ∧ At c s u (c.base+946) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r10 = c.a.gossip := by
  have addr : (c.a.q.finish.kill.free.peer * 184 + word c.a.q.finish.kill.free.peers) + c.a.state = c.a.gossip := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok191 := (e.reads (c.a.state+1328) (.inr (.inl (.stateWord fit1328))))
  have get191 : peek t.mem (c.a.state+1328) = word c.a.q.finish.kill.free.peers := by
    rw [readView]
    exact val181
  have ok193 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m193 := poke t.mem (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))
  have fr193 : Same c s m193 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image193 := loaded e fr193
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m193] at image in0 in6 ok191 get191 ok193 image193
  let path : List (Fin 262) := [189, 190, 191, 192, 193, 194]
  have run : Located c.base t path ∧ trace t path = (locatePeerEvents c) ∧ (∀ o ∈ (locatePeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locatePeerEvents,m193,addr,
      h.ipAt,h.stack,h.live,image,in0,in6,ok191,get191,ok193,image193]
  let u := roll t path
  have raw : u.mem = m193 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locatePeerEvents,m193,addr,
      h.ipAt,h.stack,h.live,image,in0,in6,ok191,get191,ok193,image193]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))) := by
    rw [raw]
    simp only [m193,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr193,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locatePeerEvents,m193,addr,
      h.ipAt,h.stack,h.live,image,in0,in6,ok191,get191,ok193,image193]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locatePeerEvents,m193,addr,
      h.ipAt,h.stack,h.live,image,in0,in6,ok191,get191,ok193,image193] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locatePeerEvents,m193,addr,
      h.ipAt,h.stack,h.live,image,in0,in6,ok191,get191,ok193,image193]


theorem copyPeer (e : Boundary rights c s)
    (h : At c s t (c.base+946))
    (in0 : t.regs.rdi = c.a.state)
    (in6 : t.regs.r10 = c.a.gossip)
    (fit80 : ∀ y, covers (c.a.gossip+80) 8 y → covers c.a.state c.a.extent y)
    (val185 : (view t.mem).read64 (c.a.gossip+80) = c.a.q.finish.kill.free.outbound)
    (fit88 : ∀ y, covers (c.a.gossip+88) 8 y → covers c.a.state c.a.extent y)
    (val187 : (view t.mem).read64 (c.a.gossip+88) = c.a.q.finish.kill.free.inbound)
    (fit72 : ∀ y, covers (c.a.gossip+72) 8 y → covers c.a.state c.a.extent y)
    (val189 : (view t.mem).read64 (c.a.gossip+72) = c.a.q.finish.kill.free.flags) :
    ∃ u, Segment rights c.base t (copyPeerEvents c) u ∧ At c s u (c.base+982) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+200) (c.a.q.finish.kill.free.outbound)).write64 (c.frame+208) (c.a.q.finish.kill.free.inbound)).write64 (c.frame+216) (c.a.q.finish.kill.free.flags)) ∧
      u.regs.rdi = c.a.state := by
  have image := loaded e h.frame
  have ok195 := (e.reads (c.a.gossip+80) (.inr (.inl (.stateWord fit80))))
  have get195 : peek t.mem (c.a.gossip+80) = c.a.q.finish.kill.free.outbound := by
    rw [readView]
    exact val185
  have ok196 := (e.writes (c.frame+200) (.inl ⟨200,by decide,by decide,by decide,rfl⟩))
  let m196 := poke t.mem (c.frame+200) (c.a.q.finish.kill.free.outbound)
  have fr196 : Same c s m196 := Same.writeAt e h.frame (.inl ⟨200,by decide,by decide,by decide,rfl⟩) _
  have image196 := loaded e fr196
  have ok197 := (e.reads (c.a.gossip+88) (.inr (.inl (.stateWord fit88))))
  have get197 : peek m196 (c.a.gossip+88) = c.a.q.finish.kill.free.inbound := by
    rw [readView]
    simp only [m196,writeView]
    rw [Unchanged.whole (p:=c.a.gossip+88) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit88) hy)))]
    exact val187
  have ok198 := (e.writes (c.frame+208) (.inl ⟨208,by decide,by decide,by decide,rfl⟩))
  let m198 := poke m196 (c.frame+208) (c.a.q.finish.kill.free.inbound)
  have fr198 : Same c s m198 := Same.writeAt e fr196 (.inl ⟨208,by decide,by decide,by decide,rfl⟩) _
  have image198 := loaded e fr198
  have ok199 := (e.reads (c.a.gossip+72) (.inr (.inl (.stateWord fit72))))
  have get199 : peek m198 (c.a.gossip+72) = c.a.q.finish.kill.free.flags := by
    rw [readView]
    simp only [m196,m198,writeView]
    rw [Unchanged.whole (p:=c.a.gossip+72) (keepStore _ _ (p:=c.frame+208) (fun y hx hy => e.stackApart y (e.slot _ ⟨208,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit72) hy))), Unchanged.whole (p:=c.a.gossip+72) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit72) hy)))]
    exact val189
  have ok200 := (e.writes (c.frame+216) (.inl ⟨216,by decide,by decide,by decide,rfl⟩))
  let m200 := poke m198 (c.frame+216) (c.a.q.finish.kill.free.flags)
  have fr200 : Same c s m200 := Same.writeAt e fr198 (.inl ⟨216,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m196,m198,m200] at image in0 in6 ok195 get195 ok196 image196 ok197 get197 ok198 image198 ok199 get199 ok200
  let path : List (Fin 262) := [195, 196, 197, 198, 199, 200]
  have run : Located c.base t path ∧ trace t path = (copyPeerEvents c) ∧ (∀ o ∈ (copyPeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyPeerEvents,m196,m198,m200,
      h.ipAt,h.stack,h.live,image,in0,in6,ok195,get195,ok196,image196,ok197,get197,ok198,image198,ok199,get199,ok200]
  let u := roll t path
  have raw : u.mem = m200 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyPeerEvents,m196,m198,m200,
      h.ipAt,h.stack,h.live,image,in0,in6,ok195,get195,ok196,image196,ok197,get197,ok198,image198,ok199,get199,ok200]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+200) (c.a.q.finish.kill.free.outbound)).write64 (c.frame+208) (c.a.q.finish.kill.free.inbound)).write64 (c.frame+216) (c.a.q.finish.kill.free.flags)) := by
    rw [raw]
    simp only [m196,m198,m200,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 200 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.outbound)) 208 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.inbound)) 216 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.flags))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr200,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyPeerEvents,m196,m198,m200,
      h.ipAt,h.stack,h.live,image,in0,in6,ok195,get195,ok196,image196,ok197,get197,ok198,image198,ok199,get199,ok200]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyPeerEvents,m196,m198,m200,
      h.ipAt,h.stack,h.live,image,in0,in6,ok195,get195,ok196,image196,ok197,get197,ok198,image198,ok199,get199,ok200] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyPeerEvents,m196,m198,m200,
      h.ipAt,h.stack,h.live,image,in0,in6,ok195,get195,ok196,image196,ok197,get197,ok198,image198,ok199,get199,ok200]


end Libp2p.YamuxFrame.X86_64
