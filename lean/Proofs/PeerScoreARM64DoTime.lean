import Proofs.PeerScoreARM64OpTimeConvert
import Proofs.PeerScoreARM64OpTimeMin
import Proofs.PeerScoreARM64OpTimeMul
import Proofs.PeerScoreARM64OpTimeAdd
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

def doTimeEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+244,[]),
   (c.base+248,[.read (c.a.params i+24) 8]),
   (c.base+252,[]),
   (c.base+256,[.read (c.a.params i+8) 8]),
   (c.base+260,[]),
   (c.base+264,[])]

theorem doTime (e : Boundary c s) (h : At c s t (c.base+244))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (inv16 : t.readVReg64 16 = x)
    (inv17 : t.readVReg64 17 = 0)
    (in12 : t.readReg64 .x12 = quanta c.a.q (c.a.q.topic i))
    (in10 : t.readReg64 .x10 = age c.a.q (c.a.q.topic i)) :
    ∃ u, Segment c.base t (doTimeEvents c i) u ∧ At c s u (c.base+268) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      u.readVReg64 16 = x ∧
      u.readVReg64 17 = timeInMesh .arm64 c.a.q (c.a.q.topic i) ∧
      u.readReg64 .x10 = age c.a.q (c.a.q.topic i) := by
  obtain ⟨u0,r0,h0,m0,c0,w0_v16,w0_v17,w0_10,w0_v0⟩ := opTimeConvert e h hi cur inv16 inv17 in10 in12
  have convert : u0.readVReg64 0 = Binary64.convert (quanta c.a.q (c.a.q.topic i)) :=
    w0_v0.trans (armConvert _)
  obtain ⟨u1,r1,h1,m1,c1,w1_v16,w1_v17,w1_10,w1_v0⟩ := opTimeMin e h0 hi c0 w0_v16 w0_v17 w0_10 convert
  obtain ⟨u2,r2,h2,m2,c2,w2_v16,w2_v17,w2_10,w2_v7⟩ := opTimeMul e h1 hi c1 w1_v16 w1_v17 w1_10 w1_v0
  obtain ⟨u3,r3,h3,m3,c3,w3_v16,w3_v17,w3_10⟩ := opTimeAdd e h2 hi c2 w2_v16 w2_v17 w2_10 w2_v7
  exact ⟨u3,(((r0.append r1).append r2).append r3),h3,(m3.trans (m2.trans (m1.trans m0))),c3,w3_v16,w3_v17,w3_10⟩

end Libp2p.PeerScore.ARM64
