import Proofs.GSRpcARM64Check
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

def Writable (s : State) (q : Request) (p : Word) := stateBytes s q p ∧ s.mem.canWrite p 1 = true

theorem inHeader (e : CallBoundary b s q) (nz : chunk q ≠ 0) (i : Nat) (hi : i < (header q).length) :
    Writable s q (origin s q+word i) :=
  ⟨payloadOwned e.valid nz hi,e.headerWrite nz i hi⟩

theorem outerLastRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+92) p w m) (st : Stable (owned s q) s.mem m)
    (can : Writable s q p) (size :  w < 128) :
    ∃ u, Segment b t (outerLast b p) u ∧ Writing s u (b+128) (p+1) w (Memory.write8 m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  have im1 := loaded e (byteStable st (a:=p) (.inr (.inl can.1)) (w.truncate 8))
  have grant := (st.2.2.1 _ _).trans can.2
  have cmpFlag : ¬128 ≤ w.toNat := by rw [BitVec.lt_def] at size; simp at size; omega
  have flag := GSAlloc.ARM64.carryFlag w 128
  simp [cmpFlag] at flag
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env ar z mem im im1 pt d grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 52) := [23, 24, 30, 31]
  have all : Located b t path ∧ trace b t path = outerLast b p ∧
      Writing s (roll b t path) (b+128) (p+1) w (Memory.write8 m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,ar,z,mem,im,im1,pt,d,grant,ambient,other,Kept,flag,Ready,Writing,outerLast]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem outerMoreRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+92) p w m) (st : Stable (owned s q) s.mem m)
    (can : Writable s q p) (size : ¬w < 128) :
    ∃ u, Segment b t (outerMore b p) u ∧ Writing s u (b+92) (p+1) (w >>> 7) (Memory.write8 m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  have im1 := loaded e (byteStable st (a:=p) (.inr (.inl can.1)) ((w ||| 128).truncate 8))
  have grant := (st.2.2.1 _ _).trans can.2
  have cmpFlag : 128 ≤ w.toNat := by rw [BitVec.lt_def] at size; simp at size; omega
  have flag := GSAlloc.ARM64.carryFlag w 128
  simp [cmpFlag] at flag
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env ar z mem im im1 pt d grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 52) := [23, 24, 25, 26, 27, 28, 29]
  have all : Located b t path ∧ trace b t path = outerMore b p ∧
      Writing s (roll b t path) (b+92) (p+1) (w >>> 7) (Memory.write8 m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,ar,z,mem,im,im1,pt,d,grant,ambient,other,Kept,flag,Ready,Writing,outerMore]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem innerLastRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+152) p w m) (st : Stable (owned s q) s.mem m)
    (can : Writable s q p) (size :  w < 128) :
    ∃ u, Segment b t (innerLast b p) u ∧ Writing s u (b+188) (p+1) w (Memory.write8 m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  have im1 := loaded e (byteStable st (a:=p) (.inr (.inl can.1)) (w.truncate 8))
  have grant := (st.2.2.1 _ _).trans can.2
  have cmpFlag : ¬128 ≤ w.toNat := by rw [BitVec.lt_def] at size; simp at size; omega
  have flag := GSAlloc.ARM64.carryFlag w 128
  simp [cmpFlag] at flag
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env ar z mem im im1 pt d grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 52) := [38, 39, 45, 46]
  have all : Located b t path ∧ trace b t path = innerLast b p ∧
      Writing s (roll b t path) (b+188) (p+1) w (Memory.write8 m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,ar,z,mem,im,im1,pt,d,grant,ambient,other,Kept,flag,Ready,Writing,innerLast]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem innerMoreRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+152) p w m) (st : Stable (owned s q) s.mem m)
    (can : Writable s q p) (size : ¬w < 128) :
    ∃ u, Segment b t (innerMore b p) u ∧ Writing s u (b+152) (p+1) (w >>> 7) (Memory.write8 m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,ar,z,mem⟩,pt,d⟩ := h
  have im := loaded e st
  have im1 := loaded e (byteStable st (a:=p) (.inr (.inl can.1)) ((w ||| 128).truncate 8))
  have grant := (st.2.2.1 _ _).trans can.2
  have cmpFlag : 128 ≤ w.toNat := by rw [BitVec.lt_def] at size; simp at size; omega
  have flag := GSAlloc.ARM64.carryFlag w 128
  simp [cmpFlag] at flag
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env ar z mem im im1 pt d grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 52) := [38, 39, 40, 41, 42, 43, 44]
  have all : Located b t path ∧ trace b t path = innerMore b p ∧
      Writing s (roll b t path) (b+152) (p+1) (w >>> 7) (Memory.write8 m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,ar,z,mem,im,im1,pt,d,grant,ambient,other,Kept,flag,Ready,Writing,innerMore]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSRpc.ARM64
