import Proofs.IdxDelARM64Finish
import Proofs.IdxDelARM64Advance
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


theorem move (e : CallBoundary b s q) {i j : Nat} {x : Entry} (hi : i < q.slots)
    (inv : Frame (b+224) s q (word i) (word j) t ∧ t.readReg64 .x8 = word x.index) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (moveTrace b (cell (ptr s) i)) u ∧ Frame (b+164) s q (word j) (word j) u ∧ u.mem = Memory.write32 t.mem (cell (ptr s) i) (value x) := by
  obtain ⟨⟨pc,live,kept,idx,key,table,slots,target,stride,lr,regs,hole,cur⟩,num⟩ := inv
  have im := loaded e st
  have addr : (ptr s) + (word i <<< (2 : Nat)) = cell (ptr s) i := by rw [cell,cell_scale]
  have after := loaded e (storeStable st hi (value x))

  have grantW : t.mem.canWrite (cell (ptr s) i) 4 = true := (st.2.2.1 _ _).trans (e.writes i hi)
  have val : (word x.index + 1#64).setWidth 32 = value x := by
    rw [← show word (x.index+1) = word x.index+1#64 by simp [word,BitVec.ofNat_add]]
    simp [value,word]
  let xs : List (Fin 65) := [56, 57, 58, 59]
  have check : Located b t xs ∧ trace b t xs = moveTrace b (cell (ptr s) i) ∧
      Frame (b+164) s q (word j) (word j) (roll b t xs) ∧ (roll b t xs).mem = Memory.write32 t.mem (cell (ptr s) i) (value x) := by
    all_goals try simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at idx key table slots target stride lr hole cur im addr after grantW num
    all_goals simp [ambient,live] at kept
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [Frame,xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,pc,live,kept,idx,key,table,slots,target,stride,lr,hole,cur,im,addr,after,grantW,num,moveTrace,val]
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
