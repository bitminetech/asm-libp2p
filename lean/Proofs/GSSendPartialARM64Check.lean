import Models.GSSendPartialARM64Run
import Proofs.GSSendPartialARM64Read
namespace Libp2p.GSSendPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

def Ready (s t : State) (loc : Word) (m : Memory) (q : Request) :=
  AtPC s t loc m ∧ arg t = arg s ∧ t.readReg64 .x2 = place q

theorem check (e : CallBoundary b s q) (z : Reserved b s q)
    (h : AtPC s t (b+84) (allocated b s q)) :
    ∃ u, Segment b t (checkPhase b s) u ∧ Ready s u (if place q = 0 then b+232 else b+96) (allocated b s q) q := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have st := z.full
  have im := fullImage e st
  have slotValue := (pointers e z).2
  have reqValue := z.placeRead
  have rr := (e.request 8 (by decide) (by decide)).1
  have g0 := st.2.1 _ _ (e.stack 24 (by decide)).1
  have g1 := st.2.1 _ _ rr
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Kept] at ip live stk env fp mem im slotValue reqValue g0 g1 sp
  have same := env
  simp [ambient,stk,live] at same
  let path : List (Fin 61) := [21, 22, 23]
  have all : Located b t path ∧ trace b t path = checkPhase b s ∧
      Ready s (roll b t path) (if place q = 0 then b+232 else b+96) (allocated b s q) q := by
    by_cases cfg : place q = 0#64 <;> simp [cfg,path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,Kept,ambient,same,im,slotValue,reqValue,g0,g1,sp,AtPC,Ready,checkPhase]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide)]
      simpa [State.readReg64,RegFile.read,h31] using regs i hi h29 h30 h31
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendPartial.ARM64
