import Proofs.PeerScoreRISCV64Condition
import Proofs.PeerScoreRISCV64Fields
import Proofs.PeerScoreRISCV64TestMeshOps
import Proofs.PeerScoreRISCV64MeshOps
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


def meshBranchEvents (c : Call) (i : Nat) :=
  meshFieldsEvents c (c.a.cell i) (c.a.params i) ++ [event c.base 84,event c.base 85] ++
  if PeerScore.Binary64.less .riscv64 (c.a.q.topic i).deliveries (c.a.q.topic i).threshold then meshTermsEvents c (c.a.params i) else []

theorem applyDeficit (e : Boundary c p s) (l : Live c p s t 82) (h : Same c p s t)
    (f : File) {i : Nat} (hi : i < c.a.q.topicCount)
    (r23 : t.regs.get? .x23 = some (c.a.cell i))
    (r22 : t.regs.get? .x22 = some (c.a.params i))
    (member : (c.a.q.topic i).membership &&& 2 ≠ 0)
    (active : (c.a.q.topic i).activation < age c.a.q (c.a.q.topic i))
    (time : f 1 = timeInMesh .riscv64 c.a.q (c.a.q.topic i)) :
    ∃ u g, Segment c.base c.caller t f (meshBranchEvents c i) u g ∧
      Live c p s u 91 ∧ Changed t u .x5 ∧ g 0 = f 0 ∧
      g 1 = mesh .riscv64 c.a.q (c.a.q.topic i) := by
  have data := e.inputs.topic i hi
  obtain ⟨a,g,loads,l1,k1,tot,subt,x,y⟩ := meshFields e l f r23 r22
    (h.cell e hi 32 (by decide) (by decide) data.deliveries)
    (h.params e hi 72 (by decide) (by decide) data.threshold)
  obtain ⟨b,cmp,l2,k2⟩ := less84 e l1 g
  have weight := h.params e hi 56 (by decide) (by decide) data.meshWeight
  have keep := k1.thenChange k2
  simp only [x,y] at l2
  cases check : PeerScore.Binary64.less .riscv64 (c.a.q.topic i).deliveries (c.a.q.topic i).threshold
  · simp only [check,Bool.false_eq_true,if_false] at l2
    refine ⟨b,g,?_,l2,keep,tot,?_⟩
    · simp only [meshBranchEvents,check,Bool.false_eq_true,if_false,List.append_nil]
      exact loads.append cmp
    · simp only [mesh,if_neg member,active,true_and,subt,time,check,Bool.false_eq_true,if_false]
  · simp only [check,if_true] at l2
    have val : Operand c p b (c.a.params i + 56) (c.a.q.topic i).meshWeight :=
      ⟨weight.allowed,weight.aligned,by unfold loadWord Placement.view;rw [keep.mem];exact weight.value⟩
    obtain ⟨d,out,arith,l3,k3,result,subtotal⟩ := meshTerms e l2 g
      ((keep.gpr .x22 (by decide) (by decide)).trans r22) val
    refine ⟨d,out,?_,l3,keep.later k3,result.trans tot,?_⟩
    · simp only [meshBranchEvents,check,if_true]
      exact (loads.append cmp).append arith
    · simp only [mesh,if_neg member,active,true_and,subtotal,subt,time,x,y,check,if_true]
      rfl

end Libp2p.PeerScore.RISCV64
