import Proofs.GSSendPruneARM64Targets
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

theorem startValue (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0)
    (h : Ready s t (b+116) (allocated b s q) q) :
    ∃ u, Segment b t (prepareWrite b s (origin s q)) u ∧
      Writing s u (b+140) (origin s q+1) (inner q) (Memory.write8 (allocated b s q) (origin s q) 34) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,mem⟩,ar,off⟩ := h
  have st := z.full
  have im := fullImage e st
  have pt := (pointers e z).1
  have can := writable e nz (ranges (ptr s) q).1
  have st1 := byteStable st (a:=origin s q) (.inl (.inr (.inl can.1))) 34
  have im1 := fullImage e st1
  have mid : peek (Memory.write8 (allocated b s q) (origin s q) 34) ((arg s)+56) = inner q := by
    have p := byteStable (unchanged (allocated b s q) (stateBytes s q)) (a:=origin s q) can.1 34
    exact (kept p (fun x a t => e.unaliased x (.inr t) (requestRange (j:=56) (by decide) a))).trans (z.inner e)
  have rr := (e.request 56 (by decide) (by decide)).1
  have g0 := st.2.1 _ _ (e.stack 16 (by decide)).1
  have g1 := st1.2.1 _ _ rr
  have g2 := (st.2.2.1 _ _).trans can.2
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,source,origin,atPayload,GSSendPrune.address] at ip live stk env fp mem ar off im im1 pt mid g0 g1 g2 sp
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [29, 30, 31, 32, 33, 34]
  have all : Located b t path ∧ trace b t path = prepareWrite b s (origin s q) ∧
      Writing s (roll b t path) (b+140) (origin s q+1) (inner q) (Memory.write8 (allocated b s q) (origin s q) 34) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,im1,pt,mid,g0,g1,g2,sp,Kept,ambient,other,prepareWrite,Cursor,Writing,topicSlot,source,origin,atPayload,GSSendPrune.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem writeKeyRun (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0) {p w : Word} {m : Memory}
    (h : Writing s t (b+176) p w m) (lt : Partial b s q m) (can : Target (ptr s) q p) :
    ∃ u, Segment b t (writeKey b s q p) u ∧ Writing s u (b+200) (p+1) (count q) (Memory.write8 m p 10) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,d⟩ := h
  have st := lt.full e z nz
  have lt1 : Partial b s q (Memory.write8 m p 10) := byteStable lt can 10
  have st1 := lt1.full e z nz
  have im := fullImage e st
  have im1 := fullImage e st1
  have part1 := lt1.topic e z nz
  have part2 := lt1.countRead e nz
  have rr := (e.request 48 (by decide) (by decide)).1
  have g0 := st1.2.1 _ _ rr
  have g1 := st1.2.1 _ _ e.topicRead
  have g2 := (st.2.2.1 _ _).trans (writable e nz can).2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,topicSlot,source,origin,atPayload,GSSendPrune.address] at ip live stk env fp mem ar off im im1 pt part1 part2 g0 g1 g2
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [44, 45, 46, 47, 48, 49]
  have all : Located b t path ∧ trace b t path = writeKey b s q p ∧
      Writing s (roll b t path) (b+200) (p+1) (count q) (Memory.write8 m p 10) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,im1,pt,part1,part2,g0,g1,g2,Kept,ambient,other,writeKey,Cursor,Writing,topicSlot,source,origin,atPayload,GSSendPrune.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendPrune.ARM64
