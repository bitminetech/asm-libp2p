import Proofs.IdxDelARM64Start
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


theorem occupied (e : CallBoundary b s q) {h : Word} {i : Nat} (hi : i < q.slots) {x : Entry}
    (hx : x ∈ q.target :: q.entries)
    (data : t.mem.read32 (cell (ptr s) i) = value x)
    (inv : Frame (b+132) s q h (word i) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (probeTrace b (cell (ptr s) i)) u ∧ Frame (b+140) s q h (word i) u ∧ u.readReg64 .x8 = word (x.index+1) ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩ := inv
  have im := loaded e st
  have grantR := st.2.1 _ _ (e.slot i hi)

  have ext := value_extend e.valid hx
  have nz : word (x.index+1) ≠ 0#64 := by
    have hi' := (e.valid.bounds x hx).1
    have lim := e.valid.upper
    exact fun h => Nat.succ_ne_zero x.index ((word_eq (i:=x.index+1) (j:=0) (by omega) (by decide)).mp h)
  have addr : (ptr s) + (word i <<< (2 : Nat)) = cell (ptr s) i := by rw [cell,cell_scale]
  let xs : List (Fin 65) := [33, 34]
  have check : Located b t xs ∧ trace b t xs = probeTrace b (cell (ptr s) i) ∧
      Frame (b+140) s q h (word i) (roll b t xs) ∧ (roll b t xs).readReg64 .x8 = word (x.index+1) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im data addr grantR
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,data,addr,grantR,probeTrace,ext,nz]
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

theorem empty (e : CallBoundary b s q) {h : Word} {i : Nat} (hi : i < q.slots)
    (data : t.mem.read32 (cell (ptr s) i) = 0)
    (inv : Frame (b+132) s q h (word i) t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (probeTrace b (cell (ptr s) i)) u ∧ Frame (b+240) s q h (word i) u ∧ u.mem = t.mem := by
  obtain ⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩ := inv
  have im := loaded e st
  have grantR := st.2.1 _ _ (e.slot i hi)
  have addr : (ptr s) + (word i <<< (2 : Nat)) = cell (ptr s) i := by rw [cell,cell_scale]
  let xs : List (Fin 65) := [33, 34]
  have check : Located b t xs ∧ trace b t xs = probeTrace b (cell (ptr s) i) ∧
      Frame (b+240) s q h (word i) (roll b t xs) ∧ (roll b t xs).mem = t.mem := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im data addr grantR
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,data,addr,grantR,probeTrace]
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
