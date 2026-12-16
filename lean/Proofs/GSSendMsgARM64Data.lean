import Proofs.GSSendMsgARM64Copy
namespace Libp2p.GSSendMsg.ARM64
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

theorem beginData (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0) {p w : Word} {m : Memory}
    (h : Writing s t (b+156) p w m) (lt : Partial b s q m) :
    ∃ u, Segment b t (prepareData b s) u ∧ Copying s u (b+168) (dataPtr (ptr s) q) p (inner q) m := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,d⟩ := h
  have st := lt.full e z nz
  have im := fullImage e st
  have part1 := lt.data e z nz
  have part2 := lt.inner e z nz
  have rr := (e.request 64 (by decide) (by decide)).1
  have g0 := st.2.1 _ _ rr
  have g1 := st.2.1 _ _ (e.request 56 (by decide) (by decide)).1
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,dataPtr,origin,atPayload,GSSendMsg.address] at ip live stk env fp mem ar off im pt part1 part2 g0 g1
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 82) := [39, 40, 41]
  have all : Located b t path ∧ trace b t path = prepareData b s ∧
      Copying s (roll b t path) (b+168) (dataPtr (ptr s) q) p (inner q) m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,pt,part1,part2,g0,g1,Kept,ambient,other,prepareData,Cursor,Copying,topicSlot,dataPtr,origin,atPayload,GSSendMsg.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem dataStep (e : CallBoundary b s q) {p src n : Word} {x : Byte} {m : Memory}
    (h : Copying s t (b+168) src p n m) (st : Stable (footprint s q) s.mem m)
    (nz : n ≠ 0#64) (can : Writable s q p) (allow : s.mem.canRead src 1 = true)
    (data : m.read8 src = x) :
    ∃ u, Segment b t (dataByte b src p) u ∧ Copying s u (b+168) (src+1) (p+1) (n-1) (Memory.write8 m p x) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,sr,len⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) x)
  have gr := st.2.1 _ _ allow
  have gw := (st.2.2.1 _ _).trans can.2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,dataPtr,origin,atPayload,GSSendMsg.address] at ip live stk env fp mem ar off im im1 pt sr len gr gw data
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 82) := [42, 43, 44, 45, 46, 47, 48]
  have all : Located b t path ∧ trace b t path = dataByte b src p ∧
      Copying s (roll b t path) (b+168) (src+1) (p+1) (n-1) (Memory.write8 m p x) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,im1,pt,sr,len,gr,gw,data,Kept,ambient,other,dataByte,Cursor,Copying,nz,topicSlot,dataPtr,origin,atPayload,GSSendMsg.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem dataEnd (e : CallBoundary b s q) {p src : Word} {m : Memory}
    (h : Copying s t (b+168) src p 0 m) (st : Stable (footprint s q) s.mem m) :
    ∃ u, Segment b t (dataDone b) u ∧ Copying s u (b+196) src p 0 m := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,sr,len⟩ := h
  have im := fullImage e st
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,dataPtr,origin,atPayload,GSSendMsg.address] at ip live stk env fp mem ar off im pt sr len
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 82) := [42]
  have all : Located b t path ∧ trace b t path = dataDone b ∧
      Copying s (roll b t path) (b+196) src p 0 m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,pt,sr,len,Kept,ambient,other,dataDone,Cursor,Copying,topicSlot,dataPtr,origin,atPayload,GSSendMsg.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendMsg.ARM64
