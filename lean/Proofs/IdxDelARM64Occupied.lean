import Proofs.IdxDelARM64Probe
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


theorem rehash (e : CallBoundary b s q) {x : Entry} {h j : Word} (ne : h ≠ word q.slots)
    (inv : Frame (b+140) s q h j t ∧ t.readReg64 .x8 = word (x.index+1)) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (occupiedTrace b) u ∧ HashStart s q h j x u b ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,num⟩ := inv
  have im := loaded e st
  have down : word (x.index+1) - 1#64 = word x.index := by
    rw [word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  let xs : List (Fin 65) := [35, 36, 37]
  have check : Located b t xs ∧ trace b t xs = occupiedTrace b ∧
      HashStart s q h j x (roll b t xs) b ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im num
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,num,occupiedTrace,HashStart,down,ne]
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

theorem search (e : CallBoundary b s q) {x : Entry} {h j : Word} (eq : h = word q.slots)
    (inv : Frame (b+140) s q h j t ∧ t.readReg64 .x8 = word (x.index+1)) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (occupiedTrace b) u ∧ Frame (b+152) s q h j u ∧ u.readReg64 .x8 = word x.index ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,num⟩ := inv
  have im := loaded e st
  have down : word (x.index+1) - 1#64 = word x.index := by
    rw [word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  let xs : List (Fin 65) := [35, 36, 37]
  have check : Located b t xs ∧ trace b t xs = occupiedTrace b ∧
      Frame (b+152) s q h j (roll b t xs) ∧ (roll b t xs).readReg64 .x8 = word x.index ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im num
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,num,occupiedTrace,HashStart,down,eq]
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

theorem hit (e : CallBoundary b s q) {x : Entry} {h j : Word} (_hx : x ∈ q.target :: q.entries)
    (test : x.index = q.target.index)
    (inv : Frame (b+152) s q h j t ∧ t.readReg64 .x8 = word x.index) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (matchTrace b) u ∧ Frame (b+160) s q h j u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,num⟩ := inv
  have im := loaded e st
  let xs : List (Fin 65) := [38, 39]
  have check : Located b t xs ∧ trace b t xs = matchTrace b ∧
      Frame (b+160) s q h j (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im num
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,num,matchTrace,test]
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

theorem miss (e : CallBoundary b s q) {x : Entry} {h j : Word} (hx : x ∈ q.target :: q.entries)
    (test : x.index ≠ q.target.index)
    (inv : Frame (b+152) s q h j t ∧ t.readReg64 .x8 = word x.index) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (matchTrace b) u ∧ Frame (b+164) s q h j u ∧ u.mem = t.mem := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,num⟩ := inv
  have im := loaded e st

  have lim := e.valid.upper
  have hi := (e.valid.bounds x hx).1
  have ht := (e.valid.bounds q.target (by simp)).1
  have ne : word x.index ≠ word q.target.index := fun eq =>
    test ((word_eq (by omega) (by omega)).mp eq)
  let xs : List (Fin 65) := [38, 39]
  have check : Located b t xs ∧ trace b t xs = matchTrace b ∧
      Frame (b+164) s q h j (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im num
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,num,matchTrace,ne]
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

theorem beginRepair (e : CallBoundary b s q) {h j : Word}
    (inv : Frame (b+160) s q h j t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (beginTrace b) u ∧ Frame (b+164) s q j j u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩ := inv
  have im := loaded e st
  let xs : List (Fin 65) := [40]
  have check : Located b t xs ∧ trace b t xs = beginTrace b ∧
      Frame (b+164) s q j j (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,beginTrace]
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
