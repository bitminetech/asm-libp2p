import Proofs.GSRpcARM64Resume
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

theorem checkChunkRun (e : CallBoundary b s q) (h : Returned b s t q) :
    ∃ u, Segment b t (checkChunk b s) u ∧ Ready s u (if chunk q = 0 then b+192 else b+76) (chunk q) (allocated s q) := by
  obtain ⟨ip,live,stk,env,regs,mem⟩ := h
  have st := allocatedOk e
  have im := loaded e st
  have slotValue := (pointers e).2
  have reqValue := receipt e
  have rr := (e.request 0 (by decide) (by decide)).1
  have g0 := st.2.1 _ _ (e.stack 24 (by decide)).1
  have g1 := st.2.1 _ _ rr
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env mem im slotValue reqValue g0 g1 sp
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 52) := [16, 17, 18]
  have all : Located b t path ∧ trace b t path = checkChunk b s ∧
      Ready s (roll b t path) (if chunk q = 0 then b+192 else b+76) (chunk q) (allocated s q) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,mem,im,slotValue,reqValue,g0,g1,sp,ambient,other,Kept,Ready,Writing,origin,start,checkChunk,beq_iff_eq]
    all_goals split <;> simp_all [ambient]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

theorem prepareWriteRun (e : CallBoundary b s q) (h : Ready s t (b+76) (chunk q) (allocated s q)) :
    ∃ u, Segment b t (prepareWrite b s) u ∧ Writing s u (b+92) (origin s q) (body q) (allocated s q) := by
  obtain ⟨ip,live,stk,env,regs,ar,z,mem⟩ := h
  have st := allocatedOk e
  have im := loaded e st
  have slotValue := (pointers e).1
  have reqValue := bodyRead e
  have rr := (e.request 32 (by decide) (by decide)).1
  have g0 := st.2.1 _ _ (e.stack 16 (by decide)).1
  have g1 := st.2.1 _ _ rr
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at ip live stk env ar z mem im slotValue reqValue g0 g1 sp
  have other := env
  simp [ambient,stk,live] at other
  let path : List (Fin 52) := [19, 20, 21, 22]
  have all : Located b t path ∧ trace b t path = prepareWrite b s ∧
      Writing s (roll b t path) (b+92) (origin s q) (body q) (allocated s q) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,ar,z,mem,im,slotValue,reqValue,g0,g1,sp,ambient,other,Kept,Ready,Writing,origin,start,prepareWrite,beq_iff_eq]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSRpc.ARM64
