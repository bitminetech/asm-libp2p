import Proofs.IdxDelARM64Finish
namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem more (e : CallBoundary b s q) {i : Nat} {h : Word} (_hi : i < q.slots) (test : i+1 < q.slots)
    (inv : Frame (b+164) s q h (word i) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (advanceTrace b) u ∧ Frame (b+132) s q h (word (i+1)) u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩ := inv
  have im := loaded e st

  have lim := e.valid.upper
  have lt : word i + 1#64 < word q.slots := by
    rw [BitVec.lt_def]
    rw [← show word (i+1) = word i + 1#64 by simp [word,BitVec.ofNat_add]]
    simp [word]
    omega
  have succ : word (i+1) = word i + 1#64 := by simp [word,BitVec.ofNat_add]
  let xs : List (Fin 65) := [41, 42, 43, 44]
  have check : Located b t xs ∧ trace b t xs = advanceTrace b ∧
      Frame (b+132) s q h (word (i+1)) (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,advanceTrace,lt,succ]
    all_goals try
      intro jj hj
      have saved := regs jj hj
      simp [State.readReg64,RegFile.read] at saved
      try simp only [ite_false,keepReg jj hj 0#5 (by decide),keepReg jj hj 1#5 (by decide),keepReg jj hj 2#5 (by decide),keepReg jj hj 3#5 (by decide),keepReg jj hj 4#5 (by decide),keepReg jj hj 5#5 (by decide),keepReg jj hj 6#5 (by decide),keepReg jj hj 7#5 (by decide),keepReg jj hj 8#5 (by decide),keepReg jj hj 9#5 (by decide),keepReg jj hj 10#5 (by decide),keepReg jj hj 11#5 (by decide),keepReg jj hj 12#5 (by decide),keepReg jj hj 13#5 (by decide),keepReg jj hj 14#5 (by decide),keepReg jj hj 15#5 (by decide)]
      exact saved
  obtain ⟨loc,tr,ready⟩ := check
  have step := loc.run
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem wrap (e : CallBoundary b s q) {i : Nat} {h : Word} (hi : i < q.slots) (test : ¬ i+1 < q.slots)
    (inv : Frame (b+164) s q h (word i) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (advanceTrace b) u ∧ Frame (b+132) s q h 0 u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩ := inv
  have im := loaded e st

  have lim := e.valid.upper
  have lt : ¬ word i + 1#64 < word q.slots := by
    rw [BitVec.lt_def]
    rw [← show word (i+1) = word i + 1#64 by simp [word,BitVec.ofNat_add]]
    simp [word]
    omega
  have succ : word (i+1) = word i + 1#64 := by simp [word,BitVec.ofNat_add]
  let xs : List (Fin 65) := [41, 42, 43, 44]
  have check : Located b t xs ∧ trace b t xs = advanceTrace b ∧
      Frame (b+132) s q h 0 (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,advanceTrace,lt,succ]
    all_goals try
      intro jj hj
      have saved := regs jj hj
      simp [State.readReg64,RegFile.read] at saved
      try simp only [ite_false,keepReg jj hj 0#5 (by decide),keepReg jj hj 1#5 (by decide),keepReg jj hj 2#5 (by decide),keepReg jj hj 3#5 (by decide),keepReg jj hj 4#5 (by decide),keepReg jj hj 5#5 (by decide),keepReg jj hj 6#5 (by decide),keepReg jj hj 7#5 (by decide),keepReg jj hj 8#5 (by decide),keepReg jj hj 9#5 (by decide),keepReg jj hj 10#5 (by decide),keepReg jj hj 11#5 (by decide),keepReg jj hj 12#5 (by decide),keepReg jj hj 13#5 (by decide),keepReg jj hj 14#5 (by decide),keepReg jj hj 15#5 (by decide)]
      exact saved
  obtain ⟨loc,tr,ready⟩ := check
  have step := loc.run
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem advance (e : CallBoundary b s q) {i : Nat} {h : Word}
    (inv : Frame (b+164) s q h (word (pos q i)) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (nextTrace b (arg s) q i) u ∧
      Frame (b+132) s q h (word (pos q (i+1))) u ∧ u.mem = t.mem := by
  rw [nextTrace,pos_next e.valid]
  by_cases lt : pos q i+1 < q.slots
  · rw [if_pos lt,if_pos lt,List.append_nil]
    exact more e (pos_lt e.valid i) lt inv st
  · rw [if_neg lt,if_neg lt]
    obtain ⟨w,path,next,mw⟩ := wrap e (pos_lt e.valid i) lt inv st
    exact ⟨w,path,next,mw⟩

end Libp2p.IdxDel.ARM64
