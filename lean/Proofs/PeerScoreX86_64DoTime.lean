import Proofs.PeerScoreX86_64Quantum
import Proofs.PeerScoreX86_64Unsigned
import Proofs.PeerScoreX86_64MinTime
import Proofs.PeerScoreX86_64OpTimeMul
import Proofs.PeerScoreX86_64OpTimeAdd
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

def doTimeEvents (c : Call) (i : Nat) : List Observation :=
  quantumEvents c i ++ unsignedEvents c i (quanta c.a.q (c.a.q.topic i)) ++
  minTimeEvents c i (Binary64.convert (quanta c.a.q (c.a.q.topic i))) ++
  opTimeMulEvents c i ++ opTimeAddEvents c i

theorem doTime (e : Boundary rights c s) (h : At c s t (c.base+277))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = 0)
    (now : peek t.mem (c.frame+0) = c.a.q.now) :
    ∃ u, Segment rights c.base t (doTimeEvents c i) u ∧ At c s u (c.base+385) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      u.regs.r8 = age c.a.q (c.a.q.topic i) ∧
      low u .x2 = timeInMesh .x86_64 c.a.q (c.a.q.topic i) := by
  obtain ⟨u0,r0,h0,m0,c0,w0,b0,q⟩ := quantum e h hi cur in2 now
  obtain ⟨u1,r1,h1,m1,c1,w1,b1,v1⟩ := unsigned e h0 hi c0 w0 b0 q
  obtain ⟨u2,r2,h2,m2,c2,w2,b2,v2⟩ := minTime e h1 hi c1 w1 b1 v1
  obtain ⟨u3,r3,h3,m3,c3,w3,b3,v3⟩ := opTimeMul e h2 hi c2 w2 b2 v2
  obtain ⟨u4,r4,h4,m4,c4,out⟩ := opTimeAdd e h3 hi c3 b3 w3 v3
  exact ⟨u4,(((r0.append r1).append r2).append r3).append r4,h4,m4.trans (m3.trans (m2.trans (m1.trans (m0)))),c4,out⟩

end Libp2p.PeerScore.X86_64
