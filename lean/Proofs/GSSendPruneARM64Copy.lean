import Proofs.GSSendPruneARM64Key
namespace Libp2p.GSSendPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

open GSRpc (code emit encoding emit_append)

def Copying (s t : State) (loc src dst n : Word) (m : Memory) :=
  Cursor s t loc dst m ∧ t.readReg64 .x3 = ptr s ∧ t.readReg64 .x4 = src ∧ t.readReg64 .x5 = n

theorem beginCopy (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0) {p w : Word} {m : Memory}
    (h : Writing s t (b+236) p w m) (lt : Partial b s q m) :
    ∃ u, Segment b t (prepareCopy b s q) u ∧ Copying s u (b+252) (source (ptr s) q) p (count q) m := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,d⟩ := h
  have st := lt.full e z nz
  have im := fullImage e st
  have part1 := lt.topic e z nz
  have part2 := lt.countRead e nz
  have rr := (e.request 48 (by decide) (by decide)).1
  have g0 := st.2.1 _ _ rr
  have g1 := st.2.1 _ _ e.topicRead
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,source,origin,atPayload,GSSendPrune.address] at ip live stk env fp mem ar off im pt part1 part2 g0 g1
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [59, 60, 61, 62]
  have all : Located b t path ∧ trace b t path = prepareCopy b s q ∧
      Copying s (roll b t path) (b+252) (source (ptr s) q) p (count q) m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,pt,part1,part2,g0,g1,Kept,ambient,other,prepareCopy,Cursor,Copying,topicSlot,source,origin,atPayload,GSSendPrune.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem copyStep (e : CallBoundary b s q) {p src n : Word} {x : Byte} {m : Memory}
    (h : Copying s t (b+252) src p n m) (st : Stable (footprint s q) s.mem m)
    (nz : n ≠ 0#64) (can : Writable s q p) (allow : s.mem.canRead src 1 = true)
    (data : m.read8 src = x) :
    ∃ u, Segment b t (copyByte b src p) u ∧ Copying s u (b+252) (src+1) (p+1) (n-1) (Memory.write8 m p x) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,sr,len⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) x)
  have gr := st.2.1 _ _ allow
  have gw := (st.2.2.1 _ _).trans can.2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,source,origin,atPayload,GSSendPrune.address] at ip live stk env fp mem ar off im im1 pt sr len gr gw data
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [63, 64, 65, 66, 67, 68, 69]
  have all : Located b t path ∧ trace b t path = copyByte b src p ∧
      Copying s (roll b t path) (b+252) (src+1) (p+1) (n-1) (Memory.write8 m p x) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,im1,pt,sr,len,gr,gw,data,Kept,ambient,other,copyByte,Cursor,Copying,nz,topicSlot,source,origin,atPayload,GSSendPrune.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem copyEnd (e : CallBoundary b s q) {p src : Word} {m : Memory}
    (h : Copying s t (b+252) src p 0 m) (st : Stable (footprint s q) s.mem m) :
    ∃ u, Segment b t (copyDone b) u ∧ Copying s u (b+280) src p 0 m := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,sr,len⟩ := h
  have im := fullImage e st
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,source,origin,atPayload,GSSendPrune.address] at ip live stk env fp mem ar off im pt sr len
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [63]
  have all : Located b t path ∧ trace b t path = copyDone b ∧
      Copying s (roll b t path) (b+280) src p 0 m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,pt,sr,len,Kept,ambient,other,copyDone,Cursor,Copying,topicSlot,source,origin,atPayload,GSSendPrune.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendPrune.ARM64
