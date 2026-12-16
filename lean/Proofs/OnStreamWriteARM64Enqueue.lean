import Proofs.OnStreamWriteARM64Nested
import Proofs.OnStreamWriteARM64IssueQueue
namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream

theorem resumeLive {pc lr x y : Word}
    (args : ChildArgs s t m pc lr x y) (env : ambient t = ambient {s with sp := frame s})
    (kept : Kept s t) (abi : Preserved t u) : Live s u lr := by
  obtain ⟨_,run,_,_,_,sp,fp,link,_⟩ := args
  exact ⟨abi.1.trans link,(congrArg State.status abi.2.1).trans run,
    (congrArg State.sp abi.2.1).trans sp,(abi.2.2 29 (by decide)).trans fp,
    abi.2.1.trans env,fun i hi ha hb hc => (abi.2.2 i hi).trans (kept i hi ha hb hc)⟩

theorem testStatus (e : CallBoundary b s q) (d : Live s t (b+108))
    (h : Stable (Rest s q) (saved s) t.mem) (z : ptr t = StreamQueue.status q.queue) :
    ∃ u, Part b s q [27] t u ∧ Live s u (if StreamQueue.status q.queue = 0 then b+136 else b+112) ∧
      u.mem = t.mem := by
  have im := loaded e (allChanges h)
  have loc : Located b t [27] := by simp [Located,address,d.pc,d.running,im,allowed]
  have tr : trace b t [27] = [event b s q 27] := by
    simp [trace,event,word,accesses,instructions,PeerRelease.ARM64.accesses,d.pc]
  refine ⟨roll b t [27],?_,?_⟩
  · exact (show Part b s q [27] t (roll b t [27]) from by
      change Segment b t [event b s q 27] _
      rw [← tr]
      exact loc.run)
  change t.readReg64 .x0 = _ at z
  by_cases ok : StreamQueue.status q.queue = 0#64 <;>
    simp [roll,scalar,address,r64,z,ok,State.setPC] <;>
      exact ⟨rfl,d.running,d.sp,d.fp,d.env,d.regs⟩

theorem tryQueue (e : CallBoundary b s q) (k : Active q) (f : Fits q)
    (d : Live s t (b+92)) (mem : t.mem = marked b s q) (y : SelectArgs s t q) :
    ∃ u, QueueRun b s q t u ∧ Live s u (if StreamQueue.status q.queue = 0 then b+136 else b+112) ∧
      u.mem = enqueue b s q (marked b s q) ∧ Stable (Rest s q) (saved s) u.mem := by
  obtain ⟨x,issue,args,env,regs⟩ := issueQueue e d mem k y
  obtain ⟨v,exec,abi,z,out,_⟩ := StreamQueue.ARM64.verified (e.enqueueEntry k f x args)
  obtain ⟨changes,done⟩ := enqueueEffect e k f args out
  obtain ⟨u,test,live,ms⟩ := testStatus e (resumeLive args env regs abi) changes z
  refine ⟨u,?_,live,ms.trans done,?_⟩
  · rw [QueueRun,if_pos ⟨k,f⟩]
    exact ⟨x,v,issue,e.enqueueEntry k f _ args,enqueueTrace e k f args,exec,test⟩
  rw [ms]; exact changes

end Libp2p.OnStreamWrite.ARM64
