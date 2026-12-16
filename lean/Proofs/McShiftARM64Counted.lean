import Proofs.McShiftARM64Read
namespace Libp2p.McShift.ARM64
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


theorem counted (e : CallBoundary b s q) (h : AtPC s t (b+12) m)
    (st : Saved s q m) {v : Word} (num : m.read64 (count s) = v) :
    ∃ u, Segment b t (inspectCount b s) u ∧ AtPC s u (if v = 0 then b+128 else b+24) m ∧ Params s u ∧ u.readReg64 .x4 = v := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have total := full st
  have im := loaded e total
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  have p16 := pop16 e st
  have r16 := total.2.1 _ _ (e.stack 16 (by decide)).1
  have read := total.2.1 _ _ e.usedRead
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at ip live stk env fp mem im sp p16 r16 read num
  have same := env
  simp [ambient,stk,live,live0] at same
  let path : List (Fin 35) := [3, 4, 5]
  have all : Located b t path ∧ trace b t path = inspectCount b s ∧
      AtPC s (roll b t path) (if v = 0 then b+128 else b+24) m ∧ Params s (roll b t path) ∧ (roll b t path).readReg64 .x4 = v := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ip,live,stk,fp,mem,Kept,ambient,same,im,sp,live0,AtPC,Params,
      inspectCount,p16,r16,read,num]
    by_cases cond : v = 0#64 <;> simp [cond,fp]
    all_goals try
      intro i hi x y z
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,prev,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.McShift.ARM64
