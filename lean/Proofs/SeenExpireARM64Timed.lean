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


theorem above (a b : Word) :
    ((AddWithCarry64 a (~~~b) true).2.c && !(AddWithCarry64 a (~~~b) true).2.z) =
      !decide (a ≤ b) := by
  change ((VarintLength.ARM64.compareFlags a b).c && !(VarintLength.ARM64.compareFlags a b).z) = _
  rw [VarintLength.ARM64.compare_carry,OnStreamClose.ARM64.compare_z]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  bv_omega

theorem timed (e : CallBoundary b s q) (h : AtPC s t (b+48) m)
    (st : Saved s q m) (args : Params s t)
    (v : SeenDropTail.Valid (dropRequest q.cfg r rs))
    (used : t.readReg64 .x4 = word (rs.length+1))
    (fields : Fields m.read64 (arg s) q.cfg)
    (stamp : m.read64 (timestamp (input s) r) = r.stamp) :
    ∃ u, Segment b t (inspectTime b s r) u ∧ AtPC s u (if expired q.cfg r then b+104 else b+116) m ∧ Params s u ∧ u.readReg64 .x5 = word r.del.target.index := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have total := full st
  have im := loaded e total
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  obtain ⟨idx,key,tab,cnt⟩ := args
  obtain ⟨_,_,head,cap,now,ttl⟩ := fields
  have slotOk := slot_eq v
  unfold slot at slotOk
  have r24 := total.2.1 _ _ (e.header 24 (by decide))
  have r32 := total.2.1 _ _ (e.header 32 (by decide))
  have r40 := total.2.1 _ _ (e.header 40 (by decide))
  have r48 := total.2.1 _ _ (e.header 48 (by decide))
  have time := total.2.1 _ _ (e.times (r.del.target.index * SeenTail.entryBytes + 40) (timestamp_fits v))
  have atTime : word r.del.target.index * 96 + input s = input s + word (r.del.target.index * SeenTail.entryBytes) := by
    rw [BitVec.add_comm,word,BitVec.ofNat_mul]
    rfl
  have atTimeOff := congrArg (fun x : Word => x + 40) atTime
  simp only [BitVec.ofNat_add,BitVec.add_assoc,word] at time
  unfold timestamp at stamp
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,count,SeenDropTail.ARM64.ptr,SeenDropTail.ARM64.arg,SeenDropTail.ARM64.input,SeenDropTail.ARM64.count,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at ip live stk env fp mem im sp used head cap now ttl stamp idx key tab cnt time r24 r32 r40 r48 slotOk atTimeOff
  have same := env
  simp [ambient,stk,live,live0] at same
  let path : List (Fin 32) := [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
  have all : Located b t path ∧ trace b t path = inspectTime b s r ∧
      AtPC s (roll b t path) (if expired q.cfg r then b+104 else b+116) m ∧ Params s (roll b t path) ∧ (roll b t path).readReg64 .x5 = word r.del.target.index := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,count,SeenDropTail.ARM64.ptr,SeenDropTail.ARM64.arg,SeenDropTail.ARM64.input,SeenDropTail.ARM64.count,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ip,live,stk,fp,mem,Kept,ambient,same,im,sp,live0,AtPC,Params,
      inspectTime,used,head,cap,now,ttl,stamp,idx,key,tab,cnt,time,r24,r32,r40,r48,slotOk,atTimeOff,timestamp,above,expired]
    by_cases cond : r.stamp + q.cfg.ttl ≤ q.cfg.now <;> simp [cond,fp,idx,key,tab,cnt, show (q.cfg.now < r.stamp + q.cfg.ttl) ↔ ¬r.stamp + q.cfg.ttl ≤ q.cfg.now by bv_omega]
    all_goals try
      intro i hi x y z
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,prev,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.SeenExpire.ARM64
