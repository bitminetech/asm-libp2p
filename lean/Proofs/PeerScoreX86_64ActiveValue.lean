import Proofs.PeerScoreX86_64MeshValue
import Proofs.PeerScoreX86_64DoFirst
import Proofs.PeerScoreX86_64DoFailure
import Proofs.PeerScoreX86_64DoInvalid
import Proofs.PeerScoreX86_64DoSum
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

def activeValueEvents (c : Call) (i : Nat) : List Observation :=
  meshEvents c i ++ doFirstEvents c i ++ doFailureEvents c i ++ doInvalidEvents c i ++ doSumEvents c i

theorem activeValue (e : Boundary rights c s) (h : At c s t (c.base+260))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (now : peek t.mem (c.frame+0) = c.a.q.now)
    (total : peek t.mem (c.frame+32) = x) :
    ∃ u, Segment rights c.base t (activeValueEvents c i) u ∧ At c s u (c.base+514) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x0 = Binary64.weighted .x86_64 x (contribution .x86_64 c.a.q (c.a.q.topic i)) (c.a.q.topic i).weight := by
  obtain ⟨u0,r0,h0,m0,c0,w0⟩ := meshValue e h hi cur now
  obtain ⟨u1,r1,h1,m1,c1,w1⟩ := doFirst e h0 hi c0 w0
  obtain ⟨u2,r2,h2,m2,c2,w2⟩ := doFailure e h1 hi c1 w1
  obtain ⟨u3,r3,h3,m3,c3,w3⟩ := doInvalid e h2 hi c2 w2
  have carry : peek u3.mem (c.frame+32) = x := by rw [m3,m2,m1,m0];exact total
  obtain ⟨u4,r4,h4,m4,c4,out⟩ := doSum e h3 hi c3 w3 carry
  exact ⟨u4,(((r0.append r1).append r2).append r3).append r4,h4,m4.trans (m3.trans (m2.trans (m1.trans (m0)))),c4,out⟩

end Libp2p.PeerScore.X86_64
