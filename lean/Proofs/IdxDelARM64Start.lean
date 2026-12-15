import Proofs.IdxDelARM64Hash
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


theorem start (e : CallBoundary b s q) :
    ∃ u, Segment b s (startTrace b (arg s)) u ∧ HashStart s q (word q.slots) (s.readReg64 .x7) q.target u b ∧ u.mem = s.mem := by
  obtain ⟨d0,d1,d2,_⟩ := e.data

  have g0 := e.header 0 (by decide)
  have g1 := e.header 1 (by decide)
  have g2 := e.header 2 (by decide)
  simp [word,ptr,arg,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at g0 g1 g2
  simp [arg,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at d0 d1 d2
  let xs : List (Fin 65) := [0, 1, 2, 3, 4]
  have check : Located b s xs ∧ trace b s xs = startTrace b (arg s) ∧
      HashStart s q (word q.slots) (s.readReg64 .x7) q.target (roll b s xs) b ∧ (roll b s xs).mem = s.mem := by
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,HashStart,startTrace,d0,d1,d2,g0,g1,g2,e.code,e.start,e.running]
    all_goals try
      intro jj hj
      try simp only [ite_false,keepReg jj hj 0#5 (by decide),keepReg jj hj 1#5 (by decide),keepReg jj hj 2#5 (by decide),keepReg jj hj 3#5 (by decide),keepReg jj hj 4#5 (by decide),keepReg jj hj 5#5 (by decide),keepReg jj hj 6#5 (by decide),keepReg jj hj 7#5 (by decide),keepReg jj hj 8#5 (by decide),keepReg jj hj 9#5 (by decide),keepReg jj hj 10#5 (by decide),keepReg jj hj 11#5 (by decide),keepReg jj hj 12#5 (by decide),keepReg jj hj 13#5 (by decide),keepReg jj hj 14#5 (by decide),keepReg jj hj 15#5 (by decide)]
  obtain ⟨loc,tr,ready⟩ := check
  have step := loc.run
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem foundHome (e : CallBoundary b s q) {x : Entry} {j acc : Word} {origin : Nat}
    (inv : Reducing s q (word q.slots) j x acc origin 0 t b) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (foundHomeTrace b) u ∧ Frame (b+132) s q (word q.slots) (word origin) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,res,count,accum,num⟩ := inv
  have im := loaded e st
  simp at pc
  let xs : List (Fin 65) := [30, 31, 32]
  have check : Located b t xs ∧ trace b t xs = foundHomeTrace b ∧
      Frame (b+132) s q (word q.slots) (word origin) (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im res num
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,res,num,foundHomeTrace]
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

theorem checkHole (e : CallBoundary b s q) {x : Entry} {h j acc : Word} {origin : Nat} (ne : h ≠ word q.slots)
    (inv : Reducing s q h j x acc origin 0 t b) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (checkTrace b) u ∧ Frame (b+180) s q h j u ∧ u.readReg64 .x9 = word origin ∧ u.readReg64 .x8 = word x.index ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,res,count,accum,num⟩ := inv
  have im := loaded e st
  simp at pc
  let xs : List (Fin 65) := [30, 31]
  have check : Located b t xs ∧ trace b t xs = checkTrace b ∧
      Frame (b+180) s q h j (roll b t xs) ∧ (roll b t xs).readReg64 .x9 = word origin ∧ (roll b t xs).readReg64 .x8 = word x.index ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im res num
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,res,num,checkTrace,ne]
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
