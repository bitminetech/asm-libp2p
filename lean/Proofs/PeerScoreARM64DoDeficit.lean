import Proofs.PeerScoreARM64OpDeficitSub
import Proofs.PeerScoreARM64OpDeficitSquare
import Proofs.PeerScoreARM64OpDeficitMul
import Proofs.PeerScoreARM64OpDeficitAdd
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def doDeficitEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+296,[]),
   (c.base+300,[]),
   (c.base+304,[.read (c.a.params i+56) 8]),
   (c.base+308,[]),
   (c.base+312,[])]

theorem doDeficit (e : Boundary c s) (h : At c s t (c.base+296))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (inv16 : t.readVReg64 16 = x)
    (inv17 : t.readVReg64 17 = y)
    (inv1 : t.readVReg64 1 = (c.a.q.topic i).threshold)
    (inv0 : t.readVReg64 0 = (c.a.q.topic i).deliveries) :
    ∃ u, Segment c.base t (doDeficitEvents c i) u ∧ At c s u (c.base+316) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      u.readVReg64 16 = x ∧
      u.readVReg64 17 = Binary64.weighted .arm64 y (Binary64.square .arm64 (Binary64.sub .arm64 (c.a.q.topic i).threshold (c.a.q.topic i).deliveries)) (c.a.q.topic i).meshWeight := by
  obtain ⟨u0,r0,h0,m0,c0,w0_v16,w0_v17,w0_v0⟩ := opDeficitSub e h hi cur inv16 inv17 inv0 inv1
  obtain ⟨u1,r1,h1,m1,c1,w1_v16,w1_v17,w1_v0⟩ := opDeficitSquare e h0 hi c0 w0_v16 w0_v17 w0_v0
  obtain ⟨u2,r2,h2,m2,c2,w2_v16,w2_v17,w2_v7⟩ := opDeficitMul e h1 hi c1 w1_v16 w1_v17 w1_v0
  obtain ⟨u3,r3,h3,m3,c3,w3_v16,w3_v17⟩ := opDeficitAdd e h2 hi c2 w2_v16 w2_v17 w2_v7
  exact ⟨u3,(((r0.append r1).append r2).append r3),h3,(m3.trans (m2.trans (m1.trans m0))),c3,w3_v16,w3_v17⟩

end Libp2p.PeerScore.ARM64
