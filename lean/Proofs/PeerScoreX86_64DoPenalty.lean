import Proofs.PeerScoreX86_64OpPenaltySub
import Proofs.PeerScoreX86_64OpPenaltySquare
import Proofs.PeerScoreX86_64OpPenaltyMul
import Proofs.PeerScoreX86_64OpPenaltyAdd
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

def doPenaltyEvents (c : Call) : List Observation :=
  opPenaltySubEvents c ++
  opPenaltySquareEvents c ++
  opPenaltyMulEvents c ++
  opPenaltyAddEvents c

theorem doPenalty (e : Boundary rights c s) (h : At c s t (c.base+706))
    (cur : Context c t)
    (in0 : low t .x0 = x)
    (in1 : low t .x1 = y)
    (in2 : low t .x2 = v) :
    ∃ u, Segment rights c.base t (doPenaltyEvents c) u ∧ At c s u (c.base+731) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = Binary64.weighted .x86_64 x (Binary64.square .x86_64 (Binary64.sub .x86_64 y v)) c.a.q.behaviourWeight := by
  obtain ⟨u0,r0,h0,m0,c0,base,diff⟩ := opPenaltySub e h cur in0 in1 in2
  obtain ⟨u1,r1,h1,m1,c1,s0,v0⟩ := opPenaltySquare e h0 c0 base diff
  obtain ⟨u2,r2,h2,m2,c2,s1,v1⟩ := opPenaltyMul e h1 c1 s0 v0
  obtain ⟨u3,r3,h3,m3,c3,out⟩ := opPenaltyAdd e h2 c2 s1 v1
  exact ⟨u3,((r0.append r1).append r2).append r3,h3,m3.trans (m2.trans (m1.trans (m0))),c3,out⟩

end Libp2p.PeerScore.X86_64
