import Proofs.SeenDropTailARM64Segments
import Proofs.SeenDropTailReference
import Proofs.IdxDelARM64Equal
namespace Libp2p.SeenDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


def Ready (b : Word) (s t : State) (q : Request) :=
  t.pc = b+24 ∧ t.status = .Running ∧ ambient t = ambient s ∧ t.sp = s.sp ∧
  ptr t = ptr s ∧ arg t = arg s ∧ input t = input s ∧ t.readReg64 .lr = s.readReg64 .lr ∧
  t.mem = s.mem.write64 (count s) (word (q.used-1)) ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem empty (e : CallBoundary b s q) (h : q.used = 0) :
    ∃ t, Segment b s (prologue b s q) t ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = s.mem := by
  have rd := e.read
  have wr := e.write
  have v := e.counter
  simp [count,State.readReg64,RegFile.read] at rd wr v
  let xs : List (Fin 6) := [0,1,2,3]
  have check : Located b s xs ∧ trace b s xs = prologue b s q ∧
      Preserved s (roll b s xs) ∧ ptr (roll b s xs) = 0 ∧ (roll b s xs).mem = s.mem := by
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,Preserved,Ready,prologue,count,rd,wr,v,h,e.code,e.start,e.running]
    all_goals try
      intro jj hj
      try simp only [ite_false,keepReg jj hj 0#5 (by decide),keepReg jj hj 4#5 (by decide)]
  obtain ⟨loc,tr,ready⟩ := check
  have step := loc.run
  rw [tr] at step
  exact ⟨_,step,ready⟩

theorem decrement (e : CallBoundary b s q) (h : q.used ≠ 0) :
    ∃ t, Segment b s (prologue b s q) t ∧ Ready b s t q := by
  obtain ⟨nz,dec⟩ := countFacts e.valid h
  change word q.used ≠ 0#64 at nz
  change word q.used - 1#64 = _ at dec
  change word q.used ≠ 0#64 at nz
  change word q.used - 1#64 = _ at dec
  have rd := e.read
  have wr := e.write
  have v := e.counter
  simp [count,State.readReg64,RegFile.read] at rd wr v
  let xs : List (Fin 6) := [0,1,4,5]
  have check : Located b s xs ∧ trace b s xs = prologue b s q ∧
      Ready b s (roll b s xs) q := by
    all_goals have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    all_goals simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,BitVec.add_assoc,Preserved,Ready,prologue,count,rd,wr,v,h,e.code,e.start,e.running,nz,dec]
    all_goals try
      intro jj hj
      try simp only [ite_false,keepReg jj hj 0#5 (by decide),keepReg jj hj 4#5 (by decide)]
  obtain ⟨loc,tr,ready⟩ := check
  have step := loc.run
  rw [tr] at step
  exact ⟨_,step,ready⟩

end Libp2p.SeenDropTail.ARM64
