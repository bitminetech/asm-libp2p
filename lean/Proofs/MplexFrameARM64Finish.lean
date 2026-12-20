import Proofs.MplexFrameARM64Invoke1
import Models.MplexFrameARM64Finish
import Proofs.MuxEndFrameARM64Equal
import Proofs.MplexFrameARM64FinishStable

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem invokeFinish (e : Boundary c s) {before : States c.a} (env : FinishEnvironment c s before)
    (h : Held c s t) (site : FinishFrameSite c t)
    (prev : before (project c.a t.mem))
    (data : EndPacket c.a.q.finish c.frame t.mem) :
    ∃ u, FinishRun c t u ∧ At c s u (c.base+744) ∧
      finishState c c.a.q.finish before (project c.a u.mem) := by
  obtain ⟨entry,inside⟩ := env t h.frame h.live site prev data
  obtain ⟨u,run,abi,_,mem,foot⟩ := MuxEndFrame.ARM64.verified entry
  obtain ⟨w,_,det,bound⟩ := MuxEndFrame.ARM64.equal.termination _ _ _ entry
  cases (det _ run).symm
  have sub (x : Word) (no : ¬c.owned x) : ¬MuxEndFrame.ARM64.owned t c.a.q.finish x :=
    fun hx => no ((inside x hx).imp_left nestedStack)

  obtain ⟨pc,eq,regs⟩ := abi
  have unchanged : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,foot.2 x (fun hx => no (inside x hx))]
  have st := MuxEndFrame.ARM64.frameResultStable entry
  have frame : Same c s u.mem :=
    ⟨fun x no => (foot.2 x (sub x no)).trans (h.frame.cells x no),
     fun x n ok => by rw [mem];exact st.2.1 x n (h.frame.read x n ok),
     fun x n ok => by rw [mem,st.2.2.1];exact h.frame.write x n ok⟩
  have live : u.status = t.status := by have hs := congrArg State.status eq; exact hs
  have sp : u.sp = t.sp := by have hs := congrArg State.sp eq; exact hs
  have keep : kept s u := by
    refine ⟨?_,?_,?_⟩
    · apply Eq.trans _ h.keep.1
      unfold retained ScoreMeshLeave.ARM64.retained
      rw [show ambient u = ambient t from eq]
    · intro j lo hi
      refine (regs j ?_).trans (h.keep.2.1 j lo hi)
      omega
    · intro j lo hi
      have v := congrArg (fun a : State => a.readVReg128 j) eq
      exact v.trans (h.keep.2.2 j lo hi)

  refine ⟨u,⟨entry,site,data,run,bound⟩,⟨⟨live.trans h.live,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,sp.trans site.stack⟩,t,prev,site,data,?_⟩
  rw [mem]
  all_goals rfl

end Libp2p.MplexFrame.ARM64
