import Proofs.PeerTopicARM64One
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.PeerTopic.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem finishLoop (e : CallBoundary b s q) (inv : Inv b s q q.n t)
    (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (doneEvents b s) u ∧ Preserved s u ∧ u.readReg64 .x0 = 0 ∧ u.mem = t.mem := by
  have im := loaded e st
  obtain ⟨pc,live,kept,srcPtr,idx,len,dstPtr,lr,regs⟩ := inv
  let xs : List (Fin 36) := [26, 27, 32, 33]
  have check : Located b t xs ∧ trace b t xs = doneEvents b s ∧
      Preserved s (roll b t xs) ∧ (roll b t xs).readReg64 .x0 = 0 ∧ (roll b t xs).mem = t.mem := by
    simp [ambient,live] at kept
    simp [State.readReg64,RegFile.read,Reg.lr] at idx len lr
    have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp [Preserved,xs,doneEvents,trace,Located,roll,scalar,r64,address,accesses,instructions,extendVal,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,pc,live,kept,idx,len,im,lr]
    all_goals intro i hi; simpa [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide)] using regs i hi
  obtain ⟨loc,tr,out⟩ := check
  exact ⟨_,tr ▸ loc.run,out⟩

theorem body_closed (e : CallBoundary b s q) (hf : fits q) (i len : Nat) (bound : i+len=q.n)
    (inv : Inv b s q i t) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment b t (body b s q i len) u ∧ Preserved s u ∧ u.readReg64 .x0 = 0 ∧
      u.mem = fill q Memory.write8 (dest (ptr s) q+40) i t.mem len := by
  induction len generalizing i t with
  | zero =>
    have eq : i = q.n := by omega
    subst i
    exact finishLoop e inv st
  | succ len ih =>
    have hi : i < q.n := by omega
    obtain ⟨z,path,step,mem⟩ := one e hf hi inv st
    have valid : Stable (owned s q) s.mem z.mem := by rw [mem]; exact payloadStable hf st hi
    obtain ⟨u,rest,preserved,ok,h⟩ := ih (i+1) (by omega) step valid
    refine ⟨u,path.append rest,preserved,ok,?_⟩
    rw [h,mem,fill]
    rfl

end Libp2p.PeerTopic.ARM64
