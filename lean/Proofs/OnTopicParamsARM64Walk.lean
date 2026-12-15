import Proofs.OnTopicParamsARM64Loop
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.OnTopicParams.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem exhausted (e : CallBoundary b s q) {i : Nat} (cur : Cursor (b+24) s q i t)
    (last : i = q.entries.length) :
    ∃ u, Segment b t (limitTrace b ++ fullTrace b) u ∧
    Frame (b+104) s u sentinel ∧ u.mem = s.mem := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,lr,regs⟩,_,total,mem⟩ := cur
  subst i
  have im := loaded e (initial s q)
  let xs : List (Fin 35) := [6, 7, 13, 14]
  have check : Located b t xs ∧ trace b t xs = limitTrace b ++ fullTrace b ∧
      Frame (b+104) s (roll b t xs) sentinel ∧ (roll b t xs).mem = s.mem := by
    simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at srcPtr outPtr idx lr total mem im
    simp [ambient,live] at kept
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp (config := {decide := true}) [Frame,Cursor,Copy,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,srcPtr,outPtr,idx,lr,total,mem,im,limitTrace,fullTrace]
    all_goals try intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] using regs i hi
  obtain ⟨loc,tr,ready⟩ := check
  exact ⟨_,tr ▸ loc.run,ready⟩

theorem vacant (e : CallBoundary b s q) {i : Nat} (cur : Cursor (b+24) s q i t)
    (hi : i < q.entries.length) (flag : s.mem.read64 (record (ptr s) q i) = 0) :
    ∃ u, Segment b t (limitTrace b ++ probeTrace b (record (ptr s) q i)) u ∧ Cursor (b+60) s q i u := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,lr,regs⟩,ptrAt,total,mem⟩ := cur
  have im := loaded e (initial s q)
  have grant := (e.scan.row i hi).2.1
  have neq : word i ≠ word q.entries.length :=
    mt (TopicFind.eq_word (Nat.le_trans (Nat.le_of_lt hi) e.scan.valid.limit) e.scan.valid.limit).mp (Nat.ne_of_lt hi)
  have next : record (ptr s) q i + 456 = record (ptr s) q (i+1) := (TopicFind.record_next _ _ _).symm
  have inc : word i + 1 = word (i+1) := (BitVec.ofNat_add i 1).symm
  let xs : List (Fin 35) := [6, 7, 8, 9]
  have check : Located b t xs ∧ trace b t xs = limitTrace b ++ probeTrace b (record (ptr s) q i) ∧
      Cursor (b+60) s q i (roll b t xs) := by
    simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at srcPtr outPtr idx lr ptrAt total mem im flag grant neq next inc
    simp [ambient,live] at kept
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp (config := {decide := true}) [Frame,Cursor,Copy,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,srcPtr,outPtr,idx,lr,ptrAt,total,mem,im,flag,grant,neq,next,inc,limitTrace,probeTrace,advanceTrace]
    all_goals try intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] using regs i hi
  obtain ⟨loc,tr,ready⟩ := check
  exact ⟨_,tr ▸ loc.run,ready⟩

theorem advance (e : CallBoundary b s q) {i : Nat} (cur : Cursor (b+24) s q i t)
    (hi : i < q.entries.length) (flag : s.mem.read64 (record (ptr s) q i) = 1) :
    ∃ u, Segment b t (limitTrace b ++ probeTrace b (record (ptr s) q i) ++ advanceTrace b) u ∧ Cursor (b+24) s q (i+1) u := by
  obtain ⟨⟨pc,live,kept,srcPtr,outPtr,idx,lr,regs⟩,ptrAt,total,mem⟩ := cur
  have im := loaded e (initial s q)
  have grant := (e.scan.row i hi).2.1
  have neq : word i ≠ word q.entries.length :=
    mt (TopicFind.eq_word (Nat.le_trans (Nat.le_of_lt hi) e.scan.valid.limit) e.scan.valid.limit).mp (Nat.ne_of_lt hi)
  have next : record (ptr s) q i + 456 = record (ptr s) q (i+1) := (TopicFind.record_next _ _ _).symm
  have inc : word i + 1 = word (i+1) := (BitVec.ofNat_add i 1).symm
  let xs : List (Fin 35) := [6, 7, 8, 9, 10, 11, 12]
  have check : Located b t xs ∧ trace b t xs = limitTrace b ++ probeTrace b (record (ptr s) q i) ++ advanceTrace b ∧
      Cursor (b+24) s q (i+1) (roll b t xs) := by
    simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at srcPtr outPtr idx lr ptrAt total mem im flag grant neq next inc
    simp [ambient,live] at kept
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp (config := {decide := true}) [Frame,Cursor,Copy,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,srcPtr,outPtr,idx,lr,ptrAt,total,mem,im,flag,grant,neq,next,inc,limitTrace,probeTrace,advanceTrace]
    all_goals try intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide)] using regs i hi
  obtain ⟨loc,tr,ready⟩ := check
  exact ⟨_,tr ▸ loc.run,ready⟩


end Libp2p.OnTopicParams.ARM64
