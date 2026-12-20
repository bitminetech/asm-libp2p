import Proofs.PeerScoreARM64OpInvalidSquare
import Proofs.PeerScoreARM64OpInvalidMul
import Proofs.PeerScoreARM64OpInvalidAdd
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def doInvalidEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+348,[.read (c.a.cell i+48) 8]),
   (c.base+352,[]),
   (c.base+356,[.read (c.a.params i+120) 8]),
   (c.base+360,[]),
   (c.base+364,[])]

theorem doInvalid (e : Boundary c s) (h : At c s t (c.base+348))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (inv16 : t.readVReg64 16 = x)
    (inv17 : t.readVReg64 17 = y) :
    ∃ u, Segment c.base t (doInvalidEvents c i) u ∧ At c s u (c.base+368) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      u.readVReg64 16 = x ∧
      u.readVReg64 17 = Binary64.weighted .arm64 y (Binary64.square .arm64 (c.a.q.topic i).invalid) (c.a.q.topic i).invalidWeight := by
  obtain ⟨u0,r0,h0,m0,c0,w0_v16,w0_v17,w0_v0⟩ := opInvalidSquare e h hi cur inv16 inv17
  obtain ⟨u1,r1,h1,m1,c1,w1_v16,w1_v17,w1_v7⟩ := opInvalidMul e h0 hi c0 w0_v16 w0_v17 w0_v0
  obtain ⟨u2,r2,h2,m2,c2,w2_v16,w2_v17⟩ := opInvalidAdd e h1 hi c1 w1_v16 w1_v17 w1_v7
  exact ⟨u2,((r0.append r1).append r2),h2,(m2.trans (m1.trans m0)),c2,w2_v16,w2_v17⟩

end Libp2p.PeerScore.ARM64
