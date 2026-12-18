import Proofs.OnPartialSendARM64Calls
namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem lookup (e : CallBoundary b s q) (good : approved q) (msgOk : msg q ≠ 0) (held : Held s u)
    (atSite : AtCall s u (b-22512) (b+124) (ptr s) (arg s) (searching s q))
    (output : out u = frame s+48) :
    ∃ v, Piece b s q u v .find ∧ Live s v (b+124) ∧ v.mem = located s q := by
  have entry := e.findEntry good msgOk u atSite output
  let v := TopicFind.ARM64.roll u (TopicFind.ARM64.callSites q.key)
  obtain ⟨exec,pc,_,memory,_,obs⟩ := TopicFind.ARM64.call_execution entry
  obtain ⟨env,regs⟩ := TopicFind.ARM64.abi_roll u (TopicFind.ARM64.callSites q.key)
  have same (j : BitVec 5) (hj : 16 ≤ j.toNat) :
      v.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    apply regs
    simp only [List.mem_cons,List.not_mem_nil]
    intro h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> first | contradiction | subst j; revert hj; decide
  refine ⟨v,⟨atSite.state,atSite.input,output,atSite.sp,entry,?_⟩,
    ⟨pc.trans atSite.ret,?_,?_,(same 29 (by decide)).trans held.1,env.trans held.2.1,
     fun j hj n m g => (same j hj).trans (held.2.2 j hj n m g)⟩,?_⟩
  · unfold TopicFind.ARM64.Run
    rw [← obs]
    exact exec.observed
  · exact (congrArg State.status env).trans atSite.running
  · exact (congrArg State.sp env).trans atSite.sp
  · refine memory.trans ?_
    change u.mem.write64 (out u) (topic q) = _
    rw [atSite.mem,output]; rfl

end Libp2p.OnPartialSend.ARM64
