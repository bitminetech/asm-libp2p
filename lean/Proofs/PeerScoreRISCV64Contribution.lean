import Proofs.PeerScoreRISCV64Fields
import Proofs.PeerScoreRISCV64FirstOps
import Proofs.PeerScoreRISCV64FailureOps
import Proofs.PeerScoreRISCV64InvalidOps
import Proofs.PeerScoreRISCV64TotalOps
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


def contributionEvents (c : Call) (i : Nat) :=
  firstTermsEvents c (c.a.cell i) (c.a.params i) ++
  failureTermsEvents c (c.a.cell i) (c.a.params i) ++
  invalidTermsEvents c (c.a.cell i) (c.a.params i) ++
  sumTopicEvents c (c.a.params i)

/-- P2, P3b and P4 follow the mesh terms. The final pair of arithmetic
    instructions weights the contribution and adds it to the topic sum. -/
theorem finishTopic (e : Boundary c p s) (l : Live c p s t 91) (h : Same c p s t)
    (f : File) {i : Nat} (hi : i < c.a.q.topicCount)
    (active : Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring)
    (r22 : t.regs.get? .x22 = some (c.a.params i))
    (r23 : t.regs.get? .x23 = some (c.a.cell i))
    (prior : f 1 = mesh .riscv64 c.a.q (c.a.q.topic i)) :
    ∃ u g, Segment c.base c.caller t f (contributionEvents c i) u g ∧
      Live c p s u 107 ∧ Preserves t u ∧
      g 0 = topicStep .riscv64 c.a.q i (f 0) := by
  have data := e.inputs.topic i hi
  obtain ⟨u1,g1,a1,l1,k1,x1,y1⟩ := firstTerms e l f r23 r22
    (h.cell e hi 24 (by decide) (by decide) data.first)
    (h.params e hi 32 (by decide) (by decide) data.firstWeight)
  obtain ⟨u2,g2,a2,l2,k2,x2,y2⟩ := failureTerms e l1 g1
    ((k1.gpr .x23 (by decide)).trans r23) ((k1.gpr .x22 (by decide)).trans r22)
    ((h.cell e hi 40 (by decide) (by decide) data.failure).later k1)
    ((h.params e hi 104 (by decide) (by decide) data.failureWeight).later k1)
  have p2 := k1.trans k2
  obtain ⟨u3,g3,a3,l3,k3,x3,y3⟩ := invalidTerms e l2 g2
    ((p2.gpr .x23 (by decide)).trans r23) ((p2.gpr .x22 (by decide)).trans r22)
    ((h.cell e hi 48 (by decide) (by decide) data.invalid).later p2)
    ((h.params e hi 120 (by decide) (by decide) data.invalidWeight).later p2)
  have p3 := p2.trans k3
  have w0 : loadWord p s (c.a.params i + word 0) = (c.a.q.topic i).weight := by
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero]; exact data.weight
  obtain ⟨u4,g4,a4,l4,k4,x4⟩ := sumTopic e l3 g3 ((p3.gpr .x22 (by decide)).trans r22)
    ((h.params e hi 0 (by decide) (by decide) w0).later p3)
  refine ⟨u4,g4,((a1.append a2).append a3).append a4,l4,p3.trans k4,?_⟩
  simp only [topicStep,if_pos active,x4,x3,x2,x1,y3,y2,y1,prior]
  rfl

end Libp2p.PeerScore.RISCV64
