import Models.MplexFrameX86_64Events
import Proofs.MplexFrameX86_64Scratch

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem getKind (e : Boundary rights c s)
    (h : At c s t (c.base+824))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (fit32 : ∀ y, covers (c.a.row+32) 8 y → covers c.a.state c.a.extent y)
    (val154 : (view t.mem).read64 (c.a.row+32) = c.a.q.finish.kill.free.kind) :
    ∃ u, Segment rights c.base t (getKindEvents c) u ∧ At c s u (c.base+844) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+120) ((0#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = c.a.row ∧
      u.regs.r10 = (c.a.q.finish.kill.free.kind - 1) := by
  have image := loaded e h.frame
  have ok162 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m162 := poke t.mem (c.frame+120) ((0#64))
  have fr162 : Same c s m162 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image162 := loaded e fr162
  have ok163 := (e.reads (c.a.row+32) (.inr (.inl (.stateWord fit32))))
  have get163 : peek m162 (c.a.row+32) = c.a.q.finish.kill.free.kind := by
    rw [readView]
    simp only [m162,writeView]
    rw [Unchanged.whole (p:=c.a.row+32) (keepStore _ _ (p:=c.frame+120) (fun y hx hy => e.stackApart y (e.slot _ ⟨120,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit32) hy)))]
    exact val154
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m162] at image in0 in3 ok162 image162 ok163 get163
  let path : List (Fin 194) := [161, 162, 163, 164]
  have run : Located c.base t path ∧ trace t path = (getKindEvents c) ∧ (∀ o ∈ (getKindEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getKindEvents,m162,
      h.ipAt,h.stack,h.live,image,in0,in3,ok162,image162,ok163,get163]
  let u := roll t path
  have raw : u.mem = m162 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getKindEvents,m162,
      h.ipAt,h.stack,h.live,image,in0,in3,ok162,image162,ok163,get163]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+120) ((0#64))) := by
    rw [raw]
    simp only [m162,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr162,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getKindEvents,m162,
      h.ipAt,h.stack,h.live,image,in0,in3,ok162,image162,ok163,get163]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getKindEvents,m162,
      h.ipAt,h.stack,h.live,image,in0,in3,ok162,image162,ok163,get163] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getKindEvents,m162,
      h.ipAt,h.stack,h.live,image,in0,in3,ok162,image162,ok163,get163]


theorem getPeer (e : Boundary rights c s)
    (h : At c s t (c.base+850))
    (in0 : t.regs.rdi = c.a.state)
    (in3 : t.regs.rcx = c.a.row)
    (fit56 : ∀ y, covers (c.a.row+56) 8 y → covers c.a.state c.a.extent y)
    (val157 : (view t.mem).read64 (c.a.row+56) = c.a.q.finish.kill.free.peer) :
    ∃ u, Segment rights c.base t (getPeerEvents c) u ∧ At c s u (c.base+854) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r10 = c.a.q.finish.kill.free.peer := by
  have image := loaded e h.frame
  have ok167 := (e.reads (c.a.row+56) (.inr (.inl (.stateWord fit56))))
  have get167 : peek t.mem (c.a.row+56) = c.a.q.finish.kill.free.peer := by
    rw [readView]
    exact val157
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in3 ok167 get167
  let path : List (Fin 194) := [167]
  have run : Located c.base t path ∧ trace t path = (getPeerEvents c) ∧ (∀ o ∈ (getPeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok167,get167]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok167,get167]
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
      h.ipAt,h.stack,h.live,image,in0,in3,ok167,get167]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok167,get167] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,in0,in3,ok167,get167]


theorem locatePeer (e : Boundary rights c s)
    (h : At c s t (c.base+860))
    (in0 : t.regs.rdi = c.a.state)
    (in6 : t.regs.r10 = c.a.q.finish.kill.free.peer)
    (fit1328 : ∀ y, covers (c.a.state+1328) 8 y → covers c.a.state c.a.extent y)
    (val161 : (view t.mem).read64 (c.a.state+1328) = word c.a.q.finish.kill.free.peers) :
    ∃ u, Segment rights c.base t (locatePeerEvents c) u ∧ At c s u (c.base+889) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r10 = c.a.gossip := by
  have addr : (c.a.q.finish.kill.free.peer * 184 + word c.a.q.finish.kill.free.peers) + c.a.state = c.a.gossip := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok172 := (e.reads (c.a.state+1328) (.inr (.inl (.stateWord fit1328))))
  have get172 : peek t.mem (c.a.state+1328) = word c.a.q.finish.kill.free.peers := by
    rw [readView]
    exact val161
  have ok174 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m174 := poke t.mem (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))
  have fr174 : Same c s m174 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image174 := loaded e fr174
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m174] at image in0 in6 ok172 get172 ok174 image174
  let path : List (Fin 194) := [170, 171, 172, 173, 174, 175]
  have run : Located c.base t path ∧ trace t path = (locatePeerEvents c) ∧ (∀ o ∈ (locatePeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locatePeerEvents,m174,addr,
      h.ipAt,h.stack,h.live,image,in0,in6,ok172,get172,ok174,image174]
  let u := roll t path
  have raw : u.mem = m174 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locatePeerEvents,m174,addr,
      h.ipAt,h.stack,h.live,image,in0,in6,ok172,get172,ok174,image174]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))) := by
    rw [raw]
    simp only [m174,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr174,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locatePeerEvents,m174,addr,
      h.ipAt,h.stack,h.live,image,in0,in6,ok172,get172,ok174,image174]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locatePeerEvents,m174,addr,
      h.ipAt,h.stack,h.live,image,in0,in6,ok172,get172,ok174,image174] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locatePeerEvents,m174,addr,
      h.ipAt,h.stack,h.live,image,in0,in6,ok172,get172,ok174,image174]


theorem copyPeer (e : Boundary rights c s)
    (h : At c s t (c.base+889))
    (in0 : t.regs.rdi = c.a.state)
    (in6 : t.regs.r10 = c.a.gossip)
    (fit80 : ∀ y, covers (c.a.gossip+80) 8 y → covers c.a.state c.a.extent y)
    (val165 : (view t.mem).read64 (c.a.gossip+80) = c.a.q.finish.kill.free.outbound)
    (fit88 : ∀ y, covers (c.a.gossip+88) 8 y → covers c.a.state c.a.extent y)
    (val167 : (view t.mem).read64 (c.a.gossip+88) = c.a.q.finish.kill.free.inbound)
    (fit72 : ∀ y, covers (c.a.gossip+72) 8 y → covers c.a.state c.a.extent y)
    (val169 : (view t.mem).read64 (c.a.gossip+72) = c.a.q.finish.kill.free.flags) :
    ∃ u, Segment rights c.base t (copyPeerEvents c) u ∧ At c s u (c.base+925) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+200) (c.a.q.finish.kill.free.outbound)).write64 (c.frame+208) (c.a.q.finish.kill.free.inbound)).write64 (c.frame+216) (c.a.q.finish.kill.free.flags)) ∧
      u.regs.rdi = c.a.state := by
  have image := loaded e h.frame
  have ok176 := (e.reads (c.a.gossip+80) (.inr (.inl (.stateWord fit80))))
  have get176 : peek t.mem (c.a.gossip+80) = c.a.q.finish.kill.free.outbound := by
    rw [readView]
    exact val165
  have ok177 := (e.writes (c.frame+200) (.inl ⟨200,by decide,by decide,by decide,rfl⟩))
  let m177 := poke t.mem (c.frame+200) (c.a.q.finish.kill.free.outbound)
  have fr177 : Same c s m177 := Same.writeAt e h.frame (.inl ⟨200,by decide,by decide,by decide,rfl⟩) _
  have image177 := loaded e fr177
  have ok178 := (e.reads (c.a.gossip+88) (.inr (.inl (.stateWord fit88))))
  have get178 : peek m177 (c.a.gossip+88) = c.a.q.finish.kill.free.inbound := by
    rw [readView]
    simp only [m177,writeView]
    rw [Unchanged.whole (p:=c.a.gossip+88) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit88) hy)))]
    exact val167
  have ok179 := (e.writes (c.frame+208) (.inl ⟨208,by decide,by decide,by decide,rfl⟩))
  let m179 := poke m177 (c.frame+208) (c.a.q.finish.kill.free.inbound)
  have fr179 : Same c s m179 := Same.writeAt e fr177 (.inl ⟨208,by decide,by decide,by decide,rfl⟩) _
  have image179 := loaded e fr179
  have ok180 := (e.reads (c.a.gossip+72) (.inr (.inl (.stateWord fit72))))
  have get180 : peek m179 (c.a.gossip+72) = c.a.q.finish.kill.free.flags := by
    rw [readView]
    simp only [m177,m179,writeView]
    rw [Unchanged.whole (p:=c.a.gossip+72) (keepStore _ _ (p:=c.frame+208) (fun y hx hy => e.stackApart y (e.slot _ ⟨208,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit72) hy))), Unchanged.whole (p:=c.a.gossip+72) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit72) hy)))]
    exact val169
  have ok181 := (e.writes (c.frame+216) (.inl ⟨216,by decide,by decide,by decide,rfl⟩))
  let m181 := poke m179 (c.frame+216) (c.a.q.finish.kill.free.flags)
  have fr181 : Same c s m181 := Same.writeAt e fr179 (.inl ⟨216,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m177,m179,m181] at image in0 in6 ok176 get176 ok177 image177 ok178 get178 ok179 image179 ok180 get180 ok181
  let path : List (Fin 194) := [176, 177, 178, 179, 180, 181]
  have run : Located c.base t path ∧ trace t path = (copyPeerEvents c) ∧ (∀ o ∈ (copyPeerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyPeerEvents,m177,m179,m181,
      h.ipAt,h.stack,h.live,image,in0,in6,ok176,get176,ok177,image177,ok178,get178,ok179,image179,ok180,get180,ok181]
  let u := roll t path
  have raw : u.mem = m181 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyPeerEvents,m177,m179,m181,
      h.ipAt,h.stack,h.live,image,in0,in6,ok176,get176,ok177,image177,ok178,get178,ok179,image179,ok180,get180,ok181]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+200) (c.a.q.finish.kill.free.outbound)).write64 (c.frame+208) (c.a.q.finish.kill.free.inbound)).write64 (c.frame+216) (c.a.q.finish.kill.free.flags)) := by
    rw [raw]
    simp only [m177,m179,m181,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 200 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.outbound)) 208 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.inbound)) 216 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.flags))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr181,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyPeerEvents,m177,m179,m181,
      h.ipAt,h.stack,h.live,image,in0,in6,ok176,get176,ok177,image177,ok178,get178,ok179,image179,ok180,get180,ok181]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyPeerEvents,m177,m179,m181,
      h.ipAt,h.stack,h.live,image,in0,in6,ok176,get176,ok177,image177,ok178,get178,ok179,image179,ok180,get180,ok181] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      copyPeerEvents,m177,m179,m181,
      h.ipAt,h.stack,h.live,image,in0,in6,ok176,get176,ok177,image177,ok178,get178,ok179,image179,ok180,get180,ok181]


end Libp2p.MplexFrame.X86_64
