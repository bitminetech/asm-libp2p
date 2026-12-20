import Proofs.PeerScoreX86_64OpInvalidSquare
import Proofs.PeerScoreX86_64OpInvalidMul
import Proofs.PeerScoreX86_64OpInvalidAdd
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

def doInvalidEvents (c : Call) (i : Nat) : List Observation :=
  opInvalidSquareEvents c i ++
  opInvalidMulEvents c i ++
  opInvalidAddEvents c i

theorem doInvalid (e : Boundary rights c s) (h : At c s t (c.base+471))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = x) :
    ∃ u, Segment rights c.base t (doInvalidEvents c i) u ∧ At c s u (c.base+495) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = Binary64.weighted .x86_64 x (Binary64.square .x86_64 (c.a.q.topic i).invalid) (c.a.q.topic i).invalidWeight := by
  obtain ⟨u0,r0,h0,m0,c0,s0,v0⟩ := opInvalidSquare e h hi cur in2
  obtain ⟨u1,r1,h1,m1,c1,s1,v1⟩ := opInvalidMul e h0 hi c0 s0 v0
  obtain ⟨u2,r2,h2,m2,c2,out⟩ := opInvalidAdd e h1 hi c1 s1 v1
  exact ⟨u2,(r0.append r1).append r2,h2,m2.trans (m1.trans (m0)),c2,out⟩

end Libp2p.PeerScore.X86_64
