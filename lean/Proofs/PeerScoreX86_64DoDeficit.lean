import Proofs.PeerScoreX86_64OpDeficitSub
import Proofs.PeerScoreX86_64OpDeficitSquare
import Proofs.PeerScoreX86_64OpDeficitMul
import Proofs.PeerScoreX86_64OpDeficitAdd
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

def doDeficitEvents (c : Call) (i : Nat) : List Observation :=
  opDeficitSubEvents c i ++
  opDeficitSquareEvents c i ++
  opDeficitMulEvents c i ++
  opDeficitAddEvents c i

theorem doDeficit (e : Boundary rights c s) (h : At c s t (c.base+409))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = x)
    (in1 : low t .x1 = y)
    (in0 : low t .x0 = v) :
    ∃ u, Segment rights c.base t (doDeficitEvents c i) u ∧ At c s u (c.base+431) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = Binary64.weighted .x86_64 x (Binary64.square .x86_64 (Binary64.sub .x86_64 y v)) (c.a.q.topic i).meshWeight := by
  obtain ⟨u0,r0,h0,m0,c0,base,diff⟩ := opDeficitSub e h hi cur in2 in1 in0
  obtain ⟨u1,r1,h1,m1,c1,s0,v0⟩ := opDeficitSquare e h0 hi c0 base diff
  obtain ⟨u2,r2,h2,m2,c2,s1,v1⟩ := opDeficitMul e h1 hi c1 s0 v0
  obtain ⟨u3,r3,h3,m3,c3,out⟩ := opDeficitAdd e h2 hi c2 s1 v1
  exact ⟨u3,((r0.append r1).append r2).append r3,h3,m3.trans (m2.trans (m1.trans (m0))),c3,out⟩

end Libp2p.PeerScore.X86_64
