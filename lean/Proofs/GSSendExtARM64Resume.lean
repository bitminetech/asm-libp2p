import Proofs.GSSendExtARM64Trace
namespace Libp2p.GSSendExt.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

def Closed (s : State) (q : Request) (m : Memory) := Stable (work s q) (spills s) m

theorem coversPush (e : CallBoundary b s q) (a : Args s t (b-44320) (b+108) (offered b s q)) :
    ∀ x, GSPush.ARM64.owned t q.push x → work s q x := by
  simp only [GSPush.ARM64.owned,GSPush.ARM64.localBytes,GSPush.ARM64.stateBytes,GSPush.ARM64.frame,
    GSPush.ARM64.ptr,GSPush.ARM64.arg,a.stack,a.request,a.state,e.valid.extent]
  rintro x (l|st|v)
  · exact .inl l
  · exact .inr (.inl st)
  · exact .inr (.inr (subrange 8 (by decide) v))

theorem published (e : CallBoundary b s q) (a : Args s t (b-44320) (b+108) (offered b s q))
    (z : Reserved b s q) (en : q.enabled ≠ 0) (nz : place q ≠ 0) :
    ∃ u, GSPush.ARM64.CallBoundary (b-44320) t q.push ∧
      GSPush.ARM64.Run (b-44320) t u q.push ∧
      AtPC s u (b+108) (publish b s q (filled b s q)) ∧
      Closed s q (publish b s q (filled b s q)) := by
  have st : Stable (footprint s q) s.mem t.mem := by
    rw [a.memory]
    exact offeredStable e.valid nz z
  have entry := publishBoundary e a st (pushInput e en nz z) (e.valid.publish nz)
  obtain ⟨u,run,abi,_,mem,foot,_⟩ := GSPush.ARM64.verified entry
  have out : GSPush.ARM64.result t q.push = publish b s q (filled b s q) := by
    unfold GSPush.ARM64.result GSPush.ARM64.spills GSPush.ARM64.frame publish
    simp only [GSPush.ARM64.ptr,GSPush.ARM64.arg,a.stack,a.fp,a.link,a.memory,a.state,a.request,offered]
  refine ⟨u,entry,run,⟨abi.1.trans a.link,(congrArg State.status abi.2.1).trans a.live,
    (congrArg State.sp abi.2.1).trans a.stack,abi.2.1.trans a.other,
    fun i hi x y z => (abi.2.2 _ hi).trans (a.regs i hi x y z),
    (abi.2.2 29 (by decide)).trans a.fp,mem.trans out⟩,?_⟩
  have done : Stable (GSPush.ARM64.owned t q.push) t.mem (GSPush.ARM64.result t q.push) :=
    thenWrite (widen (GSPush.ARM64.spilled t) (fun _ h => .inl h))
      (widen (GSPush.ARM64.finalChanges entry) (fun _ h => .inr h))
  rw [out,a.memory] at done
  have go := thenWrite (savedWork s q) z.stable
  exact thenWrite (thenWrite go (fillStable e.valid nz b s)) (widen done (coversPush e a))

theorem allocatedRun (e : CallBoundary b s q) (a : Args s t (b+7600) (b+44) (submitted b s)) :
    ∃ u, GSRpc.ARM64.CallBoundary (b+7600) t (rpc q) ∧
      GSRpc.ARM64.Run (b+7600) t u (rpc q) ∧
      AtPC s u (b+44) (allocated b s q) ∧ Reserved b s q := by
  have st : Stable (footprint s q) s.mem t.mem := by
    rw [a.memory]
    exact submittedStable b s q
  have entry := reserveBoundary e a st (input e) e.valid.reserve
  obtain ⟨u,run,abi,_,mem,_⟩ := GSRpc.ARM64.verified entry
  obtain ⟨out,z⟩ := reserved a entry
  exact ⟨u,entry,run,⟨abi.1.trans a.link,(congrArg State.status abi.2.1).trans a.live,
    (congrArg State.sp abi.2.1).trans a.stack,abi.2.1.trans a.other,
    fun i hi x y z => (abi.2.2 _ hi).trans (a.regs i hi x y z),
    (abi.2.2 29 (by decide)).trans a.fp,mem.trans out⟩,z⟩

end Libp2p.GSSendExt.ARM64
