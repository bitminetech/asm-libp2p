import Proofs.GSSendPartialARM64Targets
namespace Libp2p.GSSendPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {desc : Word} {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

open GSRpc (code emit encoding emit_append)

def Copying (desc : Word) (s t : State) (loc src dst n : Word) (m : Memory) :=
  Cursor desc s t loc dst m ∧ t.readReg64 .x3 = eventPtr s ∧ t.readReg64 .x4 = src ∧ t.readReg64 .x5 = n

theorem copyStep (e : CallBoundary b s q) {p src n : Word} {x : Byte} {m : Memory}
    (h : Copying desc s t (b+176) src p n m) (st : Stable (footprint s q) s.mem m)
    (nz : n ≠ 0#64) (can : Writable s q p) (allow : s.mem.canRead src 1 = true)
    (data : m.read8 src = x) :
    ∃ u, Segment b t (copyByte b src p) u ∧ Copying desc s u (b+176) (src+1) (p+1) (n-1) (Memory.write8 m p x) := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,sr,len⟩ := h
  have im := fullImage e st
  have im1 := fullImage e (byteStable st (a:=p) (.inl (.inr (.inl can.1))) x)
  have gr := st.2.1 _ _ allow
  have gw := (st.2.2.1 _ _).trans can.2
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,origin,atPayload,GSSendPartial.address] at ip live stk env fp mem ar off im im1 pt sr len gr gw data
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 61) := [44, 45, 46, 47, 48, 49, 50]
  have all : Located b t path ∧ trace b t path = copyByte b src p ∧
      Copying desc s (roll b t path) (b+176) (src+1) (p+1) (n-1) (Memory.write8 m p x) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,im1,pt,sr,len,gr,gw,data,Kept,ambient,other,copyByte,Cursor,Copying,nz,origin,atPayload,GSSendPartial.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem copyEnd (e : CallBoundary b s q) {p src : Word} {m : Memory}
    (h : Copying desc s t (b+176) src p 0 m) (st : Stable (footprint s q) s.mem m) :
    ∃ u, Segment b t (copyDone b) u ∧ Copying desc s u (b+204) src p 0 m := by
  obtain ⟨⟨ip,live,stk,env,regs,fp,ar,off,mem⟩,pt,sr,len⟩ := h
  have im := fullImage e st
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,origin,atPayload,GSSendPartial.address] at ip live stk env fp mem ar off im pt sr len
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 61) := [44]
  have all : Located b t path ∧ trace b t path = copyDone b ∧
      Copying desc s (roll b t path) (b+204) src p 0 m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,ar,off,im,pt,sr,len,Kept,ambient,other,copyDone,Cursor,Copying,origin,atPayload,GSSendPartial.address]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 5#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendPartial.ARM64
