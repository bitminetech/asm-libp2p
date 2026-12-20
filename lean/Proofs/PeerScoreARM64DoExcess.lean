import Proofs.PeerScoreARM64OpExcessConvert
import Proofs.PeerScoreARM64OpExcessSquare
import Proofs.PeerScoreARM64OpExcessMul
import Proofs.PeerScoreARM64OpExcessAdd
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

private theorem armConvertFn : (fun a : Word => (fixedToFp fpFormat64 true .RNE 0 a).1) =
    Binary64.convert := by
  unfold Binary64.convert
  exact funext BehaviourPenalty.ARM64.ucvtf_value

private theorem armConvert (v : Word) :
    (fixedToFp fpFormat64 true .RNE 0 v).1 = Binary64.convert v :=
  congrFun armConvertFn v

def doExcessEvents (c : Call)  : List Observation :=
  [(c.base+460,[]),
   (c.base+464,[]),
   (c.base+468,[]),
   (c.base+472,[.read (c.a.state+1000) 8]),
   (c.base+476,[]),
   (c.base+480,[])]

theorem doExcess (e : Boundary c s) (h : At c s t (c.base+460))
    (cur : Context c t)
    (inv16 : t.readVReg64 16 = x)
    (in0 : t.readReg64 .x0 = count c.a.q)
    (in9 : t.readReg64 .x9 = c.a.q.ipThreshold) :
    ∃ u, Segment c.base t (doExcessEvents c) u ∧ At c s u (c.base+484) ∧
      u.mem = t.mem ∧
      Context c u ∧
      u.readVReg64 16 = Binary64.weighted .arm64 x (Binary64.square .arm64 (Binary64.convert (count c.a.q - c.a.q.ipThreshold))) c.a.q.ipWeight := by
  obtain ⟨u0,r0,h0,m0,c0,w0_v16,w0_v0⟩ := opExcessConvert e h cur inv16 in0 in9
  have convert : u0.readVReg64 0 = Binary64.convert (count c.a.q - c.a.q.ipThreshold) :=
    w0_v0.trans (armConvert _)
  obtain ⟨u1,r1,h1,m1,c1,w1_v16,w1_v0⟩ := opExcessSquare e h0 c0 w0_v16 convert
  obtain ⟨u2,r2,h2,m2,c2,w2_v16,w2_v7⟩ := opExcessMul e h1 c1 w1_v16 w1_v0
  obtain ⟨u3,r3,h3,m3,c3,w3_v16⟩ := opExcessAdd e h2 c2 w2_v16 w2_v7
  exact ⟨u3,(((r0.append r1).append r2).append r3),h3,(m3.trans (m2.trans (m1.trans m0))),c3,w3_v16⟩

end Libp2p.PeerScore.ARM64
