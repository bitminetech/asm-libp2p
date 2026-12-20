import Proofs.PeerScoreX86_64OpExcessSquare
import Proofs.PeerScoreX86_64OpExcessMul
import Proofs.PeerScoreX86_64OpExcessAdd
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

def doExcessEvents (c : Call) : List Observation :=
  opExcessSquareEvents c ++
  opExcessMulEvents c ++
  opExcessAddEvents c

theorem doExcess (e : Boundary rights c s) (h : At c s t (c.base+662))
    (cur : Context c t)
    (in0 : low t .x0 = x)
    (in1 : low t .x1 = y) :
    ∃ u, Segment rights c.base t (doExcessEvents c) u ∧ At c s u (c.base+683) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = Binary64.weighted .x86_64 x (Binary64.square .x86_64 y) c.a.q.ipWeight := by
  obtain ⟨u0,r0,h0,m0,c0,s0,v0⟩ := opExcessSquare e h cur in0 in1
  obtain ⟨u1,r1,h1,m1,c1,s1,v1⟩ := opExcessMul e h0 c0 s0 v0
  obtain ⟨u2,r2,h2,m2,c2,out⟩ := opExcessAdd e h1 c1 s1 v1
  exact ⟨u2,(r0.append r1).append r2,h2,m2.trans (m1.trans (m0)),c2,out⟩

end Libp2p.PeerScore.X86_64
