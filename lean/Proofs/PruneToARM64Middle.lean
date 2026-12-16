import Proofs.PruneToARM64Convert
namespace Libp2p.PruneTo.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)


theorem prepareSend (e : CallBoundary b s q)
    (h : AtPC s t (b+120) (convert s (seconds q) (joined s q))) :
    ∃ u, Segment b t (middle b s) u ∧
      AtPC s u (b-6832) (convert s (seconds q) (joined s q)) ∧
      u.readReg64 .lr = b+132 ∧ ptr u = ptr s ∧ arg u = frame s+32 := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have st := full (converted e)
  have state := (readSlot e (converted e) 16 (by decide)).trans
    (readWordWrite _ _ (ptr s))
  have r0 := st.2.1 _ _ (e.stack 16 (by decide)).1
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  have im := loaded e st
  have same := env
  simp [ambient] at same
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x29] at stk r0 sp im fp state
  let path : List (Fin 35) := [30,31,32]
  have all : Located b t path ∧ trace b t path = middle b s ∧
      AtPC s (roll b t path) (b-6832) (convert s (seconds q) (joined s q)) ∧
      (roll b t path).readReg64 .lr = b+132 ∧ ptr (roll b t path) = ptr s ∧
      arg (roll b t path) = frame s+32 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      ip,live,stk,env,fp,mem,Kept,ambient,same,im,state,r0,sp,middle,AtPC,e.running]
    all_goals
      intro i hi x y z
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),prev]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.PruneTo.ARM64
