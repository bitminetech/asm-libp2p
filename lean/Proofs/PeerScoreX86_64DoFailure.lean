import Proofs.PeerScoreX86_64OpFailureMul
import Proofs.PeerScoreX86_64OpFailureAdd
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat
variable {a b d : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 28000000

def doFailureEvents (c : Call) (i : Nat) : List Observation :=
  opFailureMulEvents c i ++
  opFailureAddEvents c i

theorem doFailure (e : Boundary rights c s) (h : At c s t (c.base+451))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = x) :
    ∃ u, Segment rights c.base t (doFailureEvents c i) u ∧ At c s u (c.base+471) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = Binary64.weighted .x86_64 x (c.a.q.topic i).failure (c.a.q.topic i).failureWeight := by
  obtain ⟨u0,r0,h0,m0,c0,s0,v0⟩ := opFailureMul e h hi cur in2
  obtain ⟨u1,r1,h1,m1,c1,out⟩ := opFailureAdd e h0 hi c0 s0 v0
  exact ⟨u1,r0.append r1,h1,m1.trans (m0),c1,out⟩

end Libp2p.PeerScore.X86_64
