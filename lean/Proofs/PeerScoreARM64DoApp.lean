import Proofs.PeerScoreARM64OpAppMul
import Proofs.PeerScoreARM64OpAppAdd
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def doAppEvents (c : Call)  : List Observation :=
  [(c.base+404,[.read (c.a.peer+120) 8]),
   (c.base+408,[.read (c.a.state+992) 8]),
   (c.base+412,[]),
   (c.base+416,[])]

theorem doApp (e : Boundary c s) (h : At c s t (c.base+404))
    (cur : Context c t)
    (inv16 : t.readVReg64 16 = x) :
    ∃ u, Segment c.base t (doAppEvents c) u ∧ At c s u (c.base+420) ∧
      u.mem = t.mem ∧
      Context c u ∧
      u.readVReg64 16 = Binary64.weighted .arm64 x c.a.q.app c.a.q.appWeight := by
  obtain ⟨u0,r0,h0,m0,c0,w0_v16,w0_v7⟩ := opAppMul e h cur inv16
  obtain ⟨u1,r1,h1,m1,c1,w1_v16⟩ := opAppAdd e h0 c0 w0_v16 w0_v7
  exact ⟨u1,(r0.append r1),h1,(m1.trans m0),c1,w1_v16⟩

end Libp2p.PeerScore.ARM64
