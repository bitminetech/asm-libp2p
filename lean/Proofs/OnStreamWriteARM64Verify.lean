import Proofs.OnStreamWriteARM64Missing
import Proofs.OnStreamWriteARM64Closed
import Proofs.OnStreamWriteARM64Active
import Proofs.OnStreamWriteARM64Return
import Proofs.OnStreamWriteARM64IssueAbort
import Proofs.OnStreamWriteARM64Enqueue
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

def Finish (b : Word) (s t : State) (q : Request) :=
  ∃ u, QueueRun b s q t u ∧ ∃ v, AbortRun b s q u v ∧
    Live s v (b+136) ∧ v.mem = result b s q ∧ Stable (Rest s q) (saved s) v.mem

theorem stopped (e : CallBoundary b s q) (p : ¬Active q)
    (d : Live s t (resume b q)) (eq : t.mem = afterSelect b s q) : Finish b s t q := by
  have a : ¬(Active q ∧ Fits q) := fun h => p h.1
  have r : ¬Reject q := fun h => p h.1
  have k : route q = .ignore := (outcome e.valid).2.1.mpr p
  have point : resume b q = b+136 := by unfold resume; unfold Active at p; grind
  have memory : afterSelect b s q = checked b s q := by unfold afterSelect; unfold Active at p; grind
  rw [point] at d
  rw [memory] at eq
  refine ⟨t,by rw [QueueRun,if_neg a],t,by rw [AbortRun,if_neg r],d,?_,?_⟩
  · simp [result,reference,k,eq]
  · rw [eq]; exact restStack (checkedStable b s q) q

theorem failed (e : CallBoundary b s q) (r : Reject q)
    (d : Live s t (b+112)) (mem : t.mem = beforeAbort b s q)
    (st : Stable (Rest s q) (saved s) t.mem) :
    ∃ u, AbortRun b s q t u ∧ Live s u (b+136) ∧ u.mem = result b s q ∧
      Stable (Rest s q) (saved s) u.mem := by
  rw [mem] at st
  obtain ⟨x,issue,args,env,regs⟩ := issueAbort e d mem st
  obtain ⟨u,run,abi,_,out,foot,_⟩ := StreamAbort.ARM64.verified (e.abortEntry r _ args)
  obtain ⟨delta,final⟩ := abortChanges e r st args out foot
  refine ⟨u,?_,resumeLive args env regs abi,?_,delta⟩
  · rw [AbortRun,if_pos r]
    exact ⟨x,issue,e.abortEntry r _ args,failureTrace e r args,run⟩
  rw [final,beforeAbort,result]
  by_cases f : Fits q
  · have lack : ¬StreamQueue.Sufficient q.queue := r.2.resolve_left (fun g => g f)
    have h := (outcome e.valid).2.2.2.1.mpr ⟨r.1,f,lack⟩
    rw [if_neg ((below e.valid r.1).mpr f),reference,h]
    rfl
  · have h := (outcome e.valid).2.2.1.mpr ⟨r.1,f⟩
    have overflow : limit q < total q := by
      by_cases g : limit q < total q
      · exact g
      · exact False.elim (f ((below e.valid r.1).mp g))
    rw [if_pos overflow,reference,h]
    rfl

theorem finish (e : CallBoundary b s q) (d : Live s t (resume b q))
    (mem : t.mem = afterSelect b s q) (y : SelectArgs s t q) : Finish b s t q := by
  by_cases a : Active q
  case neg => exact stopped e a d mem
  have stay : ¬inactive q ≠ 0 := fun n => n a.2
  rw [resume,if_neg a.1,if_neg stay] at d
  rw [afterSelect,if_neg a.1,if_neg stay] at mem
  by_cases high : limit q < total q
  · have f : ¬Fits q := fun f => (below e.valid a).mpr f high
    rw [if_pos high] at d
    have h : Stable (Rest s q) (saved s) t.mem := by rw [mem]; exact restStack (markedStable b s q) q
    have eq : t.mem = beforeAbort b s q := by rw [beforeAbort,if_pos high,mem]
    exact ⟨t,by rw [QueueRun,if_neg (show ¬(Active q ∧ Fits q) from fun w => f w.2)],
      failed e ⟨a,.inl f⟩ d eq h⟩
  have f := (below e.valid a).mp high
  rw [if_neg high] at d
  obtain ⟨u,run,ready,eq,h⟩ := tryQueue e a f d mem y
  refine ⟨u,run,?_⟩
  have ok := (StreamQueue.correct (e.valid.queue a f)).1
  by_cases z : StreamQueue.status q.queue = 0
  · rw [if_pos z] at ready
    have r : ¬Reject q := fun r => (r.2.resolve_left (fun g => g f)) (ok.mp z)
    refine ⟨u,by rw [AbortRun,if_neg r],ready,?_,h⟩
    rw [result,reference,(outcome e.valid).2.2.2.2.1.mpr ⟨a,f,ok.mp z⟩]
    exact eq
  rw [if_neg z] at ready
  exact failed e ⟨a,.inr (fun k => z (ok.mpr k))⟩ ready
    (by rw [beforeAbort,if_neg high]; exact eq) h

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨x,app,d,mem⟩ := lookup e
  have selection : Selection b s x q := by
    by_cases miss : selected q = 0
    · exact selectMissing e d mem miss
    by_cases close : inactive q ≠ 0
    · exact selectClosed e d mem miss close
    · exact selectActive e d mem miss (Classical.byContradiction close)
  obtain ⟨y,sel,live,eq,args⟩ := selection
  obtain ⟨u,queue,v,abortRun,h,done,delta⟩ := finish e live eq args
  have st := allChanges delta
  obtain ⟨t,ret,abi,z,last⟩ := restore e h.pc h.running h.sp h.env h.regs st
    (keep0 e delta) (keep8 e delta)
  exact ⟨t,⟨x,y,u,v,start e,app,sel,queue,abortRun,ret⟩,abi,z,last.trans done,
    by unfold Footprint; rw [last]; exact ⟨st.1,st.2.2.2⟩⟩

end Libp2p.OnStreamWrite.ARM64
