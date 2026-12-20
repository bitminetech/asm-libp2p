import Models.RpcMsgARM64Events
import Proofs.RpcMsgARM64Scratch

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem peerAddress (e : Boundary c s)
    (h : At c s t (c.base+28))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in1 : t.readReg64 .x1 = c.a.input)
    (fit7 : c.a.readWord (c.a.input))
    (val4 : t.mem.read64 (c.a.input) = word c.a.q.peer)
    (fit8 : c.a.readWord (c.a.state+1328))
    (val5 : t.mem.read64 (c.a.state+1328) = word c.a.q.peers) :
    ∃ u, Segment c.base t (peerAddressEvents c) u ∧ At c s u (c.base+56) ∧
      u.mem = t.mem ∧
      u.readReg64 .x1 = c.a.input ∧
      u.readReg64 .x4 = ((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64))) ∧
      u.readReg64 .x5 = word c.a.q.peer := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok7 := (h.frame).read (c.a.input) 8 (e.reads (c.a.input) (.inr fit7))
  have get7 : peek t.mem (c.a.input) = word c.a.q.peer := by
    rw [readView]
    exact val4
  have ok8 := (h.frame).read (c.a.state+1328) 8 (e.reads (c.a.state+1328) (.inr fit8))
  have get8 : peek t.mem (c.a.state+1328) = word c.a.q.peers := by
    rw [readView]
    exact val5
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image align in0 in1 ok7 get7 ok8 get8
  let path : List (Fin 253) := [7, 8, 9, 10, 11, 12, 13]
  have run : Located c.base t path ∧ trace c.base t path = (peerAddressEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok7,get7,ok8,get8]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok7,get7,ok8,get8]
  have mem : u.mem = t.mem := by
    rw [raw]
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok7,get7,ok8,get8]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok7,get7,ok8,get8] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok7,get7,ok8,get8] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok7,get7,ok8,get8] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok7,get7,ok8,get8]


theorem rememberPeer (e : Boundary c s)
    (h : At c s t (c.base+56))
    (in1 : t.readReg64 .x1 = c.a.input)
    (in4 : t.readReg64 .x4 = c.a.peer)
    (in5 : t.readReg64 .x5 = word c.a.q.peer)
    (fit14 : c.a.readWord (c.a.peer))
    (val11 : t.mem.read64 (c.a.peer) = c.a.q.generation)
    (fit18 : c.a.readWord (c.a.input+8))
    (val15 : t.mem.read64 (c.a.input+8) = word c.a.q.offset)
    (fit20 : c.a.readWord (c.a.input+16))
    (val17 : t.mem.read64 (c.a.input+16) = word c.a.q.bytes.length) :
    ∃ u, Segment c.base t (rememberPeerEvents c) u ∧ At c s u (c.base+88) ∧
      u.mem = (((t.mem.write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok14 := (h.frame).read (c.a.peer) 8 (e.reads (c.a.peer) (.inr fit14))
  have get14 : peek t.mem (c.a.peer) = c.a.q.generation := by
    rw [readView]
    exact val11
  have ok17 := (h.frame).write (c.frame+48) 8 (e.writes (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  let m17 := poke t.mem (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))
  have fr17 : Same c s m17 := Same.writeAt e h.frame (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have image17 := loaded e fr17
  have ok18 := (fr17).read (c.a.input+8) 8 (e.reads (c.a.input+8) (.inr fit18))
  have get18 : peek m17 (c.a.input+8) = word c.a.q.offset := by
    rw [readView]
    simp only [m17,writeView]
    rw [Unchanged.whole (p:=c.a.input+8) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit18 hy)))]
    exact val15
  have ok19 := (fr17).write (c.frame+56) 8 (e.writes (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  let m19 := poke m17 (c.frame+56) (word c.a.q.offset)
  have fr19 : Same c s m19 := Same.writeAt e fr17 (.inl ⟨56,by decide,by decide,by decide,rfl⟩) _
  have image19 := loaded e fr19
  have ok20 := (fr19).read (c.a.input+16) 8 (e.reads (c.a.input+16) (.inr fit20))
  have get20 : peek m19 (c.a.input+16) = word c.a.q.bytes.length := by
    rw [readView]
    simp only [m17,m19,writeView]
    rw [Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨56,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit20 hy))), Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit20 hy)))]
    exact val17
  have ok21 := (fr19).write (c.frame+64) 8 (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m21 := poke m19 (c.frame+64) (word c.a.q.bytes.length)
  have fr21 : Same c s m21 := Same.writeAt e fr19 (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m17,m19,m21] at image align in1 in4 in5 ok14 get14 ok17 image17 ok18 get18 ok19 image19 ok20 get20 ok21
  let path : List (Fin 253) := [14, 15, 16, 17, 18, 19, 20, 21]
  have run : Located c.base t path ∧ trace c.base t path = (rememberPeerEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m17,m19,m21,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok14,get14,ok17,image17,ok18,get18,ok19,image19,ok20,get20,ok21]
  let u := roll c.base t path
  have raw : u.mem = m21 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m17,m19,m21,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok14,get14,ok17,image17,ok18,get18,ok19,image19,ok20,get20,ok21]
  have mem : u.mem = (((t.mem.write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))) 56 (by decide) (by decide) (by decide) (word c.a.q.offset)) 64 (by decide) (by decide) (by decide) (word c.a.q.bytes.length))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr21,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m17,m19,m21,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok14,get14,ok17,image17,ok18,get18,ok19,image19,ok20,get20,ok21]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m17,m19,m21,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok14,get14,ok17,image17,ok18,get18,ok19,image19,ok20,get20,ok21] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m17,m19,m21,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok14,get14,ok17,image17,ok18,get18,ok19,image19,ok20,get20,ok21] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m17,m19,m21,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok14,get14,ok17,image17,ok18,get18,ok19,image19,ok20,get20,ok21] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m17,m19,m21,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok14,get14,ok17,image17,ok18,get18,ok19,image19,ok20,get20,ok21]


theorem emptyFields (e : Boundary c s)
    (h : At c s t (c.base+88)) :
    ∃ u, Segment c.base t (emptyFieldsEvents c) u ∧ At c s u (c.base+112) ∧
      u.mem = (((((t.mem.write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))) := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok23 := (h.frame).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m23 := poke t.mem (c.frame+72) ((0#64))
  have fr23 : Same c s m23 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image23 := loaded e fr23
  have ok24 := (fr23).write (c.frame+80) 8 (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m24 := poke m23 (c.frame+80) ((0#64))
  have fr24 : Same c s m24 := Same.writeAt e fr23 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  have image24 := loaded e fr24
  have ok25 := (fr24).write (c.frame+88) 8 (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m25 := poke m24 (c.frame+88) ((0#64))
  have fr25 : Same c s m25 := Same.writeAt e fr24 (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image25 := loaded e fr25
  have ok26 := (fr25).write (c.frame+120) 8 (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m26 := poke m25 (c.frame+120) ((0#64))
  have fr26 : Same c s m26 := Same.writeAt e fr25 (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image26 := loaded e fr26
  have ok27 := (fr26).write (c.frame+128) 8 (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m27 := poke m26 (c.frame+128) ((0#64))
  have fr27 : Same c s m27 := Same.writeAt e fr26 (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m23,m24,m25,m26,m27] at image align ok23 image23 ok24 image24 ok25 image25 ok26 image26 ok27
  let path : List (Fin 253) := [22, 23, 24, 25, 26, 27]
  have run : Located c.base t path ∧ trace c.base t path = (emptyFieldsEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m23,m24,m25,m26,m27,
      h.ipAt,h.stack,h.live,image,align,ok23,image23,ok24,image24,ok25,image25,ok26,image26,ok27]
  let u := roll c.base t path
  have raw : u.mem = m27 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m23,m24,m25,m26,m27,
      h.ipAt,h.stack,h.live,image,align,ok23,image23,ok24,image24,ok25,image25,ok26,image26,ok27]
  have mem : u.mem = (((((t.mem.write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) ((0#64))) 80 (by decide) (by decide) (by decide) ((0#64))) 88 (by decide) (by decide) (by decide) ((0#64))) 120 (by decide) (by decide) (by decide) ((0#64))) 128 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr27,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m23,m24,m25,m26,m27,
      h.ipAt,h.stack,h.live,image,align,ok23,image23,ok24,image24,ok25,image25,ok26,image26,ok27]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m23,m24,m25,m26,m27,
      h.ipAt,h.stack,h.live,image,align,ok23,image23,ok24,image24,ok25,image25,ok26,image26,ok27] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m23,m24,m25,m26,m27,
      h.ipAt,h.stack,h.live,image,align,ok23,image23,ok24,image24,ok25,image25,ok26,image26,ok27] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m23,m24,m25,m26,m27,
      h.ipAt,h.stack,h.live,image,align,ok23,image23,ok24,image24,ok25,image25,ok26,image26,ok27] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m23,m24,m25,m26,m27,
      h.ipAt,h.stack,h.live,image,align,ok23,image23,ok24,image24,ok25,image25,ok26,image26,ok27]


end Libp2p.RpcMsg.ARM64
