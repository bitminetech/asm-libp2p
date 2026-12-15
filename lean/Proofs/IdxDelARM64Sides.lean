import Proofs.IdxDelARM64Move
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


open VarintLength.ARM64 (compareFlags compare_carry)
theorem higher {u v : Nat} (hu : u ≤ 33554432) (hv : v ≤ 33554432) :
    ((compareFlags (word u) (word v)).c && !(compareFlags (word u) (word v)).z) =
      decide (v < u) := by
  rw [compare_carry,OnStreamClose.ARM64.compare_z]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq,word_eq hu hv]
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem side0 (e : CallBoundary b s q) {h j o : Nat} {num : Word} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : ¬ j < h) (c1 : ¬ h < o)
    (inv : Frame (b+180) s q (word h) (word j) t ∧ t.readReg64 .x9 = word o ∧ t.readReg64 .x8 = num) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (decideTrace b h j o) u ∧ Frame (b+224) s q (word h) (word j) u ∧ u.readReg64 .x8 = num ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,origin,numEq⟩ := inv
  have im := loaded e st
  have d0 : h ≤ j := by omega
  have d1 : o ≤ h := by omega
  let xs : List (Fin 65) := [45, 46, 47, 48]
  have check : Located b t xs ∧ trace b t xs = decideTrace b h j o ∧
      Frame (b+224) s q (word h) (word j) (roll b t xs) ∧ (roll b t xs).readReg64 .x8 = num ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im origin numEq
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,origin,numEq,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1]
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

theorem side1 (e : CallBoundary b s q) {h j o : Nat} {num : Word} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : ¬ j < h) (c1 : h < o) (c2 : j < o)
    (inv : Frame (b+180) s q (word h) (word j) t ∧ t.readReg64 .x9 = word o ∧ t.readReg64 .x8 = num) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (decideTrace b h j o) u ∧ Frame (b+224) s q (word h) (word j) u ∧ u.readReg64 .x8 = num ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,origin,numEq⟩ := inv
  have im := loaded e st
  have d0 : h ≤ j := by omega
  have d1 : o > h := by omega
  have d2 : o > j := by omega
  have s1 : ¬ o ≤ h := by omega
  let xs : List (Fin 65) := [45, 46, 47, 48, 49, 50]
  have check : Located b t xs ∧ trace b t xs = decideTrace b h j o ∧
      Frame (b+224) s q (word h) (word j) (roll b t xs) ∧ (roll b t xs).readReg64 .x8 = num ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im origin numEq
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,origin,numEq,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,s1]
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

theorem side2 (e : CallBoundary b s q) {h j o : Nat} {num : Word} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : ¬ j < h) (c1 : h < o) (c2 : ¬ j < o)
    (inv : Frame (b+180) s q (word h) (word j) t ∧ t.readReg64 .x9 = word o ∧ t.readReg64 .x8 = num) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (decideTrace b h j o) u ∧ Frame (b+164) s q (word h) (word j) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,origin,numEq⟩ := inv
  have im := loaded e st
  have d0 : h ≤ j := by omega
  have d1 : o > h := by omega
  have d2 : o ≤ j := by omega
  have s1 : ¬ o ≤ h := by omega
  let xs : List (Fin 65) := [45, 46, 47, 48, 49, 50, 51]
  have check : Located b t xs ∧ trace b t xs = decideTrace b h j o ∧
      Frame (b+164) s q (word h) (word j) (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im origin numEq
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,origin,numEq,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,s1]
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

theorem side3 (e : CallBoundary b s q) {h j o : Nat} {num : Word} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : j < h) (c1 : h < o)
    (inv : Frame (b+180) s q (word h) (word j) t ∧ t.readReg64 .x9 = word o ∧ t.readReg64 .x8 = num) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (decideTrace b h j o) u ∧ Frame (b+164) s q (word h) (word j) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,origin,numEq⟩ := inv
  have im := loaded e st
  have d0 : h > j := by omega
  have d1 : o > h := by omega
  have s0 : ¬ h ≤ j := by omega
  have s1 : ¬ o ≤ h := by omega
  let xs : List (Fin 65) := [45, 46, 52, 53]
  have check : Located b t xs ∧ trace b t xs = decideTrace b h j o ∧
      Frame (b+164) s q (word h) (word j) (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im origin numEq
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,origin,numEq,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,s0,s1]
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

theorem side4 (e : CallBoundary b s q) {h j o : Nat} {num : Word} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : j < h) (c1 : ¬ h < o) (c2 : ¬ j < o)
    (inv : Frame (b+180) s q (word h) (word j) t ∧ t.readReg64 .x9 = word o ∧ t.readReg64 .x8 = num) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (decideTrace b h j o) u ∧ Frame (b+164) s q (word h) (word j) u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,origin,numEq⟩ := inv
  have im := loaded e st
  have d0 : h > j := by omega
  have d1 : o ≤ h := by omega
  have d2 : o ≤ j := by omega
  have s0 : ¬ h ≤ j := by omega
  let xs : List (Fin 65) := [45, 46, 52, 53, 54, 55]
  have check : Located b t xs ∧ trace b t xs = decideTrace b h j o ∧
      Frame (b+164) s q (word h) (word j) (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im origin numEq
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,origin,numEq,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,s0]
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

theorem side5 (e : CallBoundary b s q) {h j o : Nat} {num : Word} (hh : h ≤ 33554432) (hj : j ≤ 33554432)
    (ho : o ≤ 33554432) (c0 : j < h) (c1 : ¬ h < o) (c2 : j < o)
    (inv : Frame (b+180) s q (word h) (word j) t ∧ t.readReg64 .x9 = word o ∧ t.readReg64 .x8 = num) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (decideTrace b h j o) u ∧ Frame (b+224) s q (word h) (word j) u ∧ u.readReg64 .x8 = num ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,origin,numEq⟩ := inv
  have im := loaded e st
  have d0 : h > j := by omega
  have d1 : o ≤ h := by omega
  have d2 : o > j := by omega
  have s0 : ¬ h ≤ j := by omega
  let xs : List (Fin 65) := [45, 46, 52, 53, 54, 55]
  have check : Located b t xs ∧ trace b t xs = decideTrace b h j o ∧
      Frame (b+224) s q (word h) (word j) (roll b t xs) ∧ (roll b t xs).readReg64 .x8 = num ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im origin numEq
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,origin,numEq,decideTrace,sideTrace,lowTrace,highTrace,stayTrace,wrapHighTrace,wrapLowTrace,higher hh hj,higher ho hh,higher ho hj,c0,c1,d0,d1,c2,d2,s0]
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
