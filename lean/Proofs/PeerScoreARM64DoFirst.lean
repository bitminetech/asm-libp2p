import Proofs.PeerScoreARM64OpFirstMul
import Proofs.PeerScoreARM64OpFirstAdd
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def doFirstEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+316,[.read (c.a.cell i+24) 8]),
   (c.base+320,[.read (c.a.params i+32) 8]),
   (c.base+324,[]),
   (c.base+328,[])]

theorem doFirst (e : Boundary c s) (h : At c s t (c.base+316))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (inv16 : t.readVReg64 16 = x)
    (inv17 : t.readVReg64 17 = y) :
    ∃ u, Segment c.base t (doFirstEvents c i) u ∧ At c s u (c.base+332) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      u.readVReg64 16 = x ∧
      u.readVReg64 17 = Binary64.weighted .arm64 y (c.a.q.topic i).first (c.a.q.topic i).firstWeight := by
  obtain ⟨u0,r0,h0,m0,c0,w0_v16,w0_v17,w0_v7⟩ := opFirstMul e h hi cur inv16 inv17
  obtain ⟨u1,r1,h1,m1,c1,w1_v16,w1_v17⟩ := opFirstAdd e h0 hi c0 w0_v16 w0_v17 w0_v7
  exact ⟨u1,(r0.append r1),h1,(m1.trans m0),c1,w1_v16,w1_v17⟩

end Libp2p.PeerScore.ARM64
