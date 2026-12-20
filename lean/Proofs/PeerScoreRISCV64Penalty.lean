import Proofs.PeerScoreRISCV64Condition
import Proofs.PeerScoreRISCV64Fields
import Proofs.PeerScoreRISCV64TestPenaltyOps
import Proofs.PeerScoreRISCV64PenaltyOps
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


def penaltyBranchEvents (c : Call) :=
  penaltyFieldsEvents c c.a.peer c.a.state ++ [event c.base 142,event c.base 143] ++
  if PeerScore.Binary64.less .riscv64 c.a.q.behaviourThreshold c.a.q.behaviour then penaltyTermsEvents c c.a.state else []

theorem applyPenalty (e : Boundary c p s) (l : Live c p s t 140) (h : Same c p s t)
    (f : File) (r9 : t.regs.get? .x9 = some c.a.peer)
    (r25 : t.regs.get? .x25 = some c.a.state) :
    ∃ u g, Segment c.base c.caller t f (penaltyBranchEvents c) u g ∧
      Live c p s u 149 ∧ Changed t u .x5 ∧ g 0 = penalty .riscv64 c.a.q (f 0) := by
  obtain ⟨a,g,loads,l1,k1,tot,x,y⟩ := penaltyFields e l f r9 r25
    (h.peer e 128 (by decide) (by decide) e.inputs.behaviour)
    (h.header e 1024 (by decide) (by decide) e.inputs.behaviourThreshold)
  obtain ⟨b,cmp,l2,k2⟩ := less142 e l1 g
  have weight := h.header e 1016 (by decide) (by decide) e.inputs.behaviourWeight
  have keep := k1.thenChange k2
  simp only [x,y] at l2
  cases check : PeerScore.Binary64.less .riscv64 c.a.q.behaviourThreshold c.a.q.behaviour
  · simp only [check,Bool.false_eq_true,if_false] at l2
    refine ⟨b,g,?_,l2,keep,?_⟩
    · simp only [penaltyBranchEvents,check,Bool.false_eq_true,if_false,List.append_nil]
      exact loads.append cmp
    · simp only [penalty,tot,check,Bool.false_eq_true,if_false]
  · simp only [check,if_true] at l2
    have val : Operand c p b (c.a.state + 1016) c.a.q.behaviourWeight :=
      ⟨weight.allowed,weight.aligned,by unfold loadWord Placement.view;rw [keep.mem];exact weight.value⟩
    obtain ⟨d,out,arith,l3,k3,result⟩ := penaltyTerms e l2 g
      ((keep.gpr .x25 (by decide) (by decide)).trans r25) val
    refine ⟨d,out,?_,l3,keep.later k3,?_⟩
    · simp only [penaltyBranchEvents,check,if_true]
      exact (loads.append cmp).append arith
    · simp only [penalty,result,tot,x,y,check,if_true]
      rfl

end Libp2p.PeerScore.RISCV64
