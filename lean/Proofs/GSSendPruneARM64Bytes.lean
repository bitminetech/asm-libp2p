import Proofs.GSSendPruneARM64Fill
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

def Writable (s : State) (q : Request) (p : Word) := stateBytes s q p ∧ s.mem.canWrite p 1 = true

def Cursor (s t : State) (pc x : Word) (m : Memory) :=
  t.pc = pc ∧ t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧ Kept s t ∧ t.readReg64 .x29 = frame s ∧ (arg t) = (arg s) ∧ t.readReg64 .x2 = x ∧ t.mem = m

def Writing (s t : State) (pc x w : Word) (m : Memory) :=
  Cursor s t pc x m ∧ t.readReg64 .x3 = (ptr s) ∧ t.readReg64 .x4 = w

theorem outerLastRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+140) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable s q p) (size :  w < 128) :
    ∃ u, Segment b t (outerLast b p) u ∧ Writing s u (b+176) (p+1) w (Memory.write8 m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) (w.truncate 8))
  have grant := (st.2.2.1 _ _).trans can.2
  have cmpFlag : ¬128 ≤ w.toNat := by rw [BitVec.lt_def] at size; simp at size; omega
  have flag := GSAlloc.ARM64.carryFlag w 128
  simp [cmpFlag] at flag
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp ar z mem im im1 pt d grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [35, 36, 42, 43]
  have all : Located b t path ∧ trace b t path = outerLast b p ∧
      Writing s (roll b t path) (b+176) (p+1) w (Memory.write8 m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,ar,z,mem,im,im1,pt,d,grant,ambient,other,Kept,flag,Cursor,Writing,outerLast]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem outerMoreRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+140) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable s q p) (size : ¬w < 128) :
    ∃ u, Segment b t (outerMore b p) u ∧ Writing s u (b+140) (p+1) (w >>> 7) (Memory.write8 m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) ((w ||| 128).truncate 8))
  have grant := (st.2.2.1 _ _).trans can.2
  have cmpFlag : 128 ≤ w.toNat := by rw [BitVec.lt_def] at size; simp at size; omega
  have flag := GSAlloc.ARM64.carryFlag w 128
  simp [cmpFlag] at flag
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp ar z mem im im1 pt d grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [35, 36, 37, 38, 39, 40, 41]
  have all : Located b t path ∧ trace b t path = outerMore b p ∧
      Writing s (roll b t path) (b+140) (p+1) (w >>> 7) (Memory.write8 m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,ar,z,mem,im,im1,pt,d,grant,ambient,other,Kept,flag,Cursor,Writing,outerMore]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem innerLastRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+200) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable s q p) (size :  w < 128) :
    ∃ u, Segment b t (innerLast b p) u ∧ Writing s u (b+236) (p+1) w (Memory.write8 m p (w.truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) (w.truncate 8))
  have grant := (st.2.2.1 _ _).trans can.2
  have cmpFlag : ¬128 ≤ w.toNat := by rw [BitVec.lt_def] at size; simp at size; omega
  have flag := GSAlloc.ARM64.carryFlag w 128
  simp [cmpFlag] at flag
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp ar z mem im im1 pt d grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [50, 51, 57, 58]
  have all : Located b t path ∧ trace b t path = innerLast b p ∧
      Writing s (roll b t path) (b+236) (p+1) w (Memory.write8 m p (w.truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,ar,z,mem,im,im1,pt,d,grant,ambient,other,Kept,flag,Cursor,Writing,innerLast]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem innerMoreRun (e : CallBoundary b s q) {p w : Word} {m : Memory}
    (h : Writing s t (b+200) p w m) (st : Stable (footprint s q) s.mem m)
    (can : Writable s q p) (size : ¬w < 128) :
    ∃ u, Segment b t (innerMore b p) u ∧ Writing s u (b+200) (p+1) (w >>> 7) (Memory.write8 m p ((w ||| 128).truncate 8)) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,z,mem⟩,pt,d⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) ((w ||| 128).truncate 8))
  have grant := (st.2.2.1 _ _).trans can.2
  have cmpFlag : 128 ≤ w.toNat := by rw [BitVec.lt_def] at size; simp at size; omega
  have flag := GSAlloc.ARM64.carryFlag w 128
  simp [cmpFlag] at flag
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env fp ar z mem im im1 pt d grant
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 90) := [50, 51, 52, 53, 54, 55, 56]
  have all : Located b t path ∧ trace b t path = innerMore b p ∧
      Writing s (roll b t path) (b+200) (p+1) (w >>> 7) (Memory.write8 m p ((w ||| 128).truncate 8)) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,ar,z,mem,im,im1,pt,d,grant,ambient,other,Kept,flag,Cursor,Writing,innerMore]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendPrune.ARM64
