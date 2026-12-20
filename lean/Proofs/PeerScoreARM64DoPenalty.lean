import Proofs.PeerScoreARM64OpPenaltySub
import Proofs.PeerScoreARM64OpPenaltySquare
import Proofs.PeerScoreARM64OpPenaltyMul
import Proofs.PeerScoreARM64OpPenaltyAdd
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def doPenaltyEvents (c : Call)  : List Observation :=
  [(c.base+500,[]),
   (c.base+504,[]),
   (c.base+508,[.read (c.a.state+1016) 8]),
   (c.base+512,[]),
   (c.base+516,[])]

theorem doPenalty (e : Boundary c s) (h : At c s t (c.base+500))
    (cur : Context c t)
    (inv16 : t.readVReg64 16 = x)
    (inv0 : t.readVReg64 0 = c.a.q.behaviour)
    (inv1 : t.readVReg64 1 = c.a.q.behaviourThreshold) :
    ∃ u, Segment c.base t (doPenaltyEvents c) u ∧ At c s u (c.base+520) ∧
      u.mem = t.mem ∧
      Context c u ∧
      u.readVReg64 16 = Binary64.weighted .arm64 x (Binary64.square .arm64 (Binary64.sub .arm64 c.a.q.behaviour c.a.q.behaviourThreshold)) c.a.q.behaviourWeight := by
  obtain ⟨u0,r0,h0,m0,c0,w0_v16,w0_v0⟩ := opPenaltySub e h cur inv16 inv0 inv1
  obtain ⟨u1,r1,h1,m1,c1,w1_v16,w1_v0⟩ := opPenaltySquare e h0 c0 w0_v16 w0_v0
  obtain ⟨u2,r2,h2,m2,c2,w2_v16,w2_v7⟩ := opPenaltyMul e h1 c1 w1_v16 w1_v0
  obtain ⟨u3,r3,h3,m3,c3,w3_v16⟩ := opPenaltyAdd e h2 c2 w2_v16 w2_v7
  exact ⟨u3,(((r0.append r1).append r2).append r3),h3,(m3.trans (m2.trans (m1.trans m0))),c3,w3_v16⟩

end Libp2p.PeerScore.ARM64
