import Proofs.SeenExpireARM64Read
namespace Libp2p.SeenExpire.ARM64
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
variable {r : Row} {rs : List Row}

theorem restore (e : CallBoundary b s q) (h : AtPC s t (b+116) (m))
    (closed : Saved s q m) :
    ∃ u, Segment b t (epilogue b s) u ∧ Preserved s u ∧ ptr u = 0 ∧ u.mem = m := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have st := full closed
  have fp0 := pop0 e closed
  have lr := pop8 e closed
  have r0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  have im := loaded e st
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,count,SeenDropTail.ARM64.ptr,SeenDropTail.ARM64.arg,SeenDropTail.ARM64.input,SeenDropTail.ARM64.count,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Kept] at ip live stk env fp mem im fp0 lr r0 r1 sp
  have same := env
  simp [ambient,stk,live,live0] at same
  let path : List (Fin 32) := [29, 30, 31]
  have all : Located b t path ∧ trace b t path = epilogue b s ∧
      Preserved s (roll b t path) ∧ ptr (roll b t path) = 0 ∧ (roll b t path).mem = m := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,count,SeenDropTail.ARM64.ptr,SeenDropTail.ARM64.arg,SeenDropTail.ARM64.input,SeenDropTail.ARM64.count,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ip,live,stk,env,fp,mem,Kept,ambient,same,im,fp0,lr,r0,r1,sp,Preserved,epilogue,live0]
    all_goals
      intro i hi
      by_cases z : i = 31#5
      · subst i; rfl
      by_cases x : i = 29#5
      · subst i; simp
      by_cases y : i = 30#5
      · subst i; simp
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,keepSmall hi 0#5 (by decide),prev]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩


end Libp2p.SeenExpire.ARM64
