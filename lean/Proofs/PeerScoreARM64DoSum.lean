import Proofs.PeerScoreARM64OpSumMul
import Proofs.PeerScoreARM64OpSumAdd
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def doSumEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+368,[.read (c.a.params i+0) 8]),
   (c.base+372,[]),
   (c.base+376,[])]

theorem doSum (e : Boundary c s) (h : At c s t (c.base+368))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (inv16 : t.readVReg64 16 = x)
    (inv17 : t.readVReg64 17 = y) :
    ∃ u, Segment c.base t (doSumEvents c i) u ∧ At c s u (c.base+380) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      u.readVReg64 16 = Binary64.weighted .arm64 x y (c.a.q.topic i).weight := by
  obtain ⟨u0,r0,h0,m0,c0,w0_v16,w0_v7⟩ := opSumMul e h hi cur inv16 inv17
  obtain ⟨u1,r1,h1,m1,c1,w1_v16⟩ := opSumAdd e h0 hi c0 w0_v16 w0_v7
  exact ⟨u1,(r0.append r1),h1,(m1.trans m0),c1,w1_v16⟩

end Libp2p.PeerScore.ARM64
