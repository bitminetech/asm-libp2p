import Proofs.OnStreamWriteX86_64Missing
import Proofs.OnStreamWriteX86_64Closed
import Proofs.OnStreamWriteX86_64Active
import Proofs.OnStreamWriteX86_64Return
import Proofs.OnStreamWriteX86_64IssueAbort
import Proofs.OnStreamWriteX86_64Enqueue
namespace Libp2p.OnStreamWrite.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open StreamQueue.X86_64 (weaken self)

def Finish (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ u, QueueRun r b s q t u ∧ ∃ v, AbortRun r b s q u v ∧
    Live s v (b+154) ∧ v.mem = result b s q ∧ Stable (Rest s q) (saved s) v.mem

theorem stopped (e : Boundary r b s q) (p : ¬Active q)
    (d : Live s t (resume b q)) (eq : t.mem = afterSelect b s q) : Finish r b s t q := by
  have a : ¬(Active q ∧ Fits q) := fun h => p h.1
  have reject : ¬Reject q := fun h => p h.1
  have k : route q = .ignore := (outcome e.valid).2.1.mpr p
  have point : resume b q = b+154 := by unfold resume; unfold Active at p; grind
  have memory : afterSelect b s q = checked b s q := by unfold afterSelect; unfold Active at p; grind
  rw [point] at d
  rw [memory] at eq
  refine ⟨t,by rw [QueueRun,if_neg a],t,by rw [AbortRun,if_neg reject],d,?_,?_⟩
  · simp [result,reference,k,eq]
  · rw [eq]; exact restStack (checkedStable e) q

theorem failed (e : Boundary r b s q) (reject : Reject q)
    (d : Live s t (b+126)) (mem : t.mem = beforeAbort b s q)
    (st : Stable (Rest s q) (saved s) t.mem) :
    ∃ u, AbortRun r b s q t u ∧ Live s u (b+154) ∧ u.mem = result b s q ∧
      Stable (Rest s q) (saved s) u.mem := by
  rw [mem] at st
  obtain ⟨x,issue,args,regs⟩ := issueAbort e d mem st
  obtain ⟨u,run,abi,_,out,foot,_⟩ := StreamAbort.X86_64.verified (e.abortEntry reject _ args)
  obtain ⟨delta,final⟩ := abortChanges e reject st args out foot
  refine ⟨u,?_,resumeLive args regs abi,?_,delta⟩
  · rw [AbortRun,if_pos reject]
    exact ⟨x,issue,e.abortEntry reject _ args,failureTrace e reject args,run⟩
  rw [final,beforeAbort,result]
  by_cases f : Fits q
  · have lack : ¬StreamQueue.Sufficient q.queue := reject.2.resolve_left (fun g => g f)
    have h := (outcome e.valid).2.2.2.1.mpr ⟨reject.1,f,lack⟩
    rw [if_neg ((below e.valid reject.1).mpr f),reference,h]
    rfl
  · have h := (outcome e.valid).2.2.1.mpr ⟨reject.1,f⟩
    have overflow : limit q < total q := by
      by_cases g : limit q < total q
      · exact g
      · exact False.elim (f ((below e.valid reject.1).mp g))
    rw [if_pos overflow,reference,h]
    rfl

theorem finish (e : Boundary r b s q) (d : Live s t (resume b q))
    (mem : t.mem = afterSelect b s q) (y : SelectArgs s t q) : Finish r b s t q := by
  by_cases a : Active q
  case neg => exact stopped e a d mem
  have stay : ¬inactive q ≠ 0 := fun n => n a.2
  rw [resume,if_neg a.1,if_neg stay] at d
  rw [afterSelect,if_neg a.1,if_neg stay] at mem
  by_cases high : limit q < total q
  · have f : ¬Fits q := fun f => (below e.valid a).mpr f high
    rw [if_pos high] at d
    have h : Stable (Rest s q) (saved s) t.mem := by rw [mem]; exact restStack (markedStable e) q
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
    have reject : ¬Reject q := fun reject => (reject.2.resolve_left (fun g => g f)) (ok.mp z)
    refine ⟨u,by rw [AbortRun,if_neg reject],ready,?_,h⟩
    rw [result,reference,(outcome e.valid).2.2.2.2.1.mpr ⟨a,f,ok.mp z⟩]
    exact eq
  rw [if_neg z] at ready
  exact failed e ⟨a,.inr (fun k => z (ok.mpr k))⟩ ready
    (by rw [beforeAbort,if_neg high]; exact eq) h

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Footprint s t q := by
  obtain ⟨x,app,d,mem⟩ := lookup e
  have selection : Selection r b s x q := by
    by_cases miss : selected q = 0
    · exact selectMissing e d mem miss
    by_cases close : inactive q ≠ 0
    · exact selectClosed e d mem miss close
    · exact selectActive e d mem miss (Classical.byContradiction close)
  obtain ⟨y,sel,live,eq,args⟩ := selection
  obtain ⟨u,queue,v,abortRun,h,done,delta⟩ := finish e live eq args
  have st := allChanges delta
  obtain ⟨t,ret,abi,z,last⟩ := restore e h st
  exact ⟨t,⟨x,y,u,v,start e,app,sel,queue,abortRun,ret⟩,abi,z,last.trans done,
    by unfold Footprint; rw [last]; exact st⟩


end Libp2p.OnStreamWrite.X86_64
