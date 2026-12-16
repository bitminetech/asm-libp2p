import Proofs.GSRpcARM64Emit
namespace Libp2p.GSRpc.ARM64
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

theorem writeKeyRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+128) p w m) (st : Stable (owned s q) s.mem m)
    (lt : Stable (stateBytes s q) (allocated s q) m) (can : Writable s q p) :
    ∃ u, Segment b t (writeKey b s p) u ∧ Writing s u (b+152) (p+1) q.length (Memory.write8 m p ((tag q).truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  have im1 := loaded e (byteStable st (a:=p) (.inr (.inl can.1)) ((tag q).truncate 8))
  have part1 := (pieces e lt).1
  have st1 := byteStable lt (a:=p) can.1 ((tag q).truncate 8)
  have part2 := (pieces e st1).2
  have rr := (e.request 24 (by decide) (by decide)).1
  have rr1 := (e.request 16 (by decide) (by decide)).1
  have g0 := st.2.1 _ _ rr
  have g1 := (byteStable st (a:=p) (.inr (.inl can.1)) ((tag q).truncate 8)).2.1 _ _ rr1
  have grant := (st.2.2.1 _ _).trans can.2
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,tag,PBHead.callerKey] at ip live stk env ar z mem pt d im im1 part1 part2 g0 g1 grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 52) := [32, 33, 34, 35, 36, 37]
  have all : Located b t path ∧ trace b t path = writeKey b s p ∧
      Writing s (roll b t path) (b+152) (p+1) q.length (Memory.write8 m p ((tag q).truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,ar,z,mem,pt,d,im,im1,part1,part2,g0,g1,grant,ambient,other,Kept,Ready,Writing,writeKey,tag,PBHead.callerKey]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem finishBytesRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+188) p w m) (st : Stable (owned s q) s.mem m) :
    ∃ u, Segment b t (finishBytes b) u ∧ Ready s u (b+192) (p-(ptr s)) m := by
  obtain ⟨⟨ip,live,stk,env,regs,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,tag,PBHead.callerKey] at ip live stk env ar z mem pt d im
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 52) := [47]
  have all : Located b t path ∧ trace b t path = finishBytes b ∧
      Ready s (roll b t path) (b+192) (p-(ptr s)) m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,ar,z,mem,pt,d,im,ambient,other,Kept,Ready,Writing,finishBytes]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSRpc.ARM64
