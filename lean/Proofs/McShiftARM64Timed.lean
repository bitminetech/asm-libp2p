import Proofs.McShiftARM64Locate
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


theorem above (a b : Word) :
    ((AddWithCarry64 a (~~~b) true).2.c && !(AddWithCarry64 a (~~~b) true).2.z) =
      !decide (a ≤ b) := by
  change ((VarintLength.ARM64.compareFlags a b).c && !(VarintLength.ARM64.compareFlags a b).z) = _
  rw [VarintLength.ARM64.compare_carry,OnStreamClose.ARM64.compare_z]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  bv_omega

theorem timed (e : CallBoundary b s q) (h : AtPC s t (b+64) m)
    (st : Saved s q m) (args : Ready s t q.cfg r)
    (fields : Fields m.read64 (ptr s) q.cfg)
    (stamp : m.read64 (ptr s+offset q.cfg r+64) = r.stamp)
    (clock : s.mem.canRead (ptr s+offset q.cfg r+64) 8 = true) :
    ∃ u, Segment b t (compareWindow b s q.cfg r) u ∧
      AtPC s u (if expired q.cfg r then b+88 else b+128) m ∧ Ready s u q.cfg r := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have total := full st
  have im := loaded e total
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  obtain ⟨idx,old,capReg,strideReg,off,row⟩ := args
  have now := fields.now
  have ttl := fields.ttl
  have time := total.2.1 _ _ clock
  have rd808 := total.2.1 _ _ (e.header 808 (by decide))
  have rd1568 := total.2.1 _ _ (e.header 1568 (by decide))
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at ip live stk env fp mem im sp idx old capReg strideReg off row now ttl rd808 rd1568 time stamp
  have same := env
  simp [ambient,stk,live,live0] at same
  let path : List (Fin 35) := [16,17,18,19,20,21]
  have all : Located b t path ∧ trace b t path = compareWindow b s q.cfg r ∧
      AtPC s (roll b t path) (if expired q.cfg r then b+88 else b+128) m ∧ Ready s (roll b t path) q.cfg r := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ip,live,stk,fp,mem,Kept,ambient,same,im,sp,live0,AtPC,Params,
      compareWindow,old,capReg,strideReg,row,now,ttl,stamp,idx,Ready,off,time,
      rd808,rd1568,above,expired]
    by_cases cond : r.stamp + q.cfg.ttl ≤ q.cfg.now <;> simp [cond,fp,idx,old,capReg,strideReg,off,row, show (q.cfg.now < r.stamp + q.cfg.ttl) ↔ ¬r.stamp + q.cfg.ttl ≤ q.cfg.now by bv_omega]
    all_goals try
      intro i hi x y z
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,prev,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.McShift.ARM64
