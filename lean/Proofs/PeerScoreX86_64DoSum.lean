import Proofs.PeerScoreX86_64OpSumMul
import Proofs.PeerScoreX86_64OpSumAdd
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

def doSumEvents (c : Call) (i : Nat) : List Observation :=
  opSumMulEvents c i ++
  opSumAddEvents c i

theorem doSum (e : Boundary rights c s) (h : At c s t (c.base+495))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = x)
    (total : peek t.mem (c.frame+32) = y) :
    ∃ u, Segment rights c.base t (doSumEvents c i) u ∧ At c s u (c.base+514) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x0 = Binary64.weighted .x86_64 y x (c.a.q.topic i).weight := by
  obtain ⟨u0,r0,h0,m0,c0,product⟩ := opSumMul e h hi cur in2
  have carry : peek u0.mem (c.frame+32) = y := m0.symm ▸ total
  obtain ⟨u1,r1,h1,m1,c1,out⟩ := opSumAdd e h0 hi c0 product carry
  exact ⟨u1,r0.append r1,h1,m1.trans (m0),c1,out⟩

end Libp2p.PeerScore.X86_64
