import Proofs.OnStreamCloseARM64Ready
import Proofs.IdxDelARM64Frame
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


open IdxAdd (incoming incoming_word reduceStep reduce_word reduce reduced_lt)
open VarintLength.ARM64 (compareFlags compare_carry)

theorem stepRound (e : CallBoundary b s q) {x : Entry} {h j acc : Word} {n rem : Nat}
    (inv : Reducing s q h j x acc rem (n+1) t b) (st : Stable (owned s q) s.mem t.mem)
    (bound : rem < q.slots) (left : n < 64) :
    ∃ u, Segment b t (roundTrace b) u ∧ Reducing s q h j x (acc+acc) (reduceStep q.slots acc rem) n u b ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,res,count,accum,num⟩ := inv
  simp at pc
  have im := loaded e st
  have down : BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  have last : (BitVec.ofNat 64 (n+1) == 1#64) = decide (n = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    change ((n+1) % 2^64 = 1) ↔ n = 0
    omega
  have result := reduce_word acc bound e.valid.upper
  dsimp only at result
  have selected :
      (if (compareFlags (BitVec.ofNat 64 (incoming acc rem)) (BitVec.ofNat 64 q.slots)).c then
        BitVec.ofNat 64 (incoming acc rem) - BitVec.ofNat 64 q.slots else BitVec.ofNat 64 (incoming acc rem)) =
          BitVec.ofNat 64 (reduceStep q.slots acc rem) := by
    simpa only [compare_carry, decide_eq_true_eq] using result
  let xs : List (Fin 65) := [23, 24, 25, 26, 27, 28, 29]
  have check : Located b t xs ∧ trace b t xs = roundTrace b ∧
      Reducing s q h j x (acc+acc) (reduceStep q.slots acc rem) n (roll b t xs) b ∧ (roll b t xs).mem = t.mem := by
    all_goals simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im res count accum num
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    by_cases hn : n = 0
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,res,count,accum,num,Reducing,roundTrace,down,last,hn,incoming_word,selected]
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

end Libp2p.IdxDel.ARM64
