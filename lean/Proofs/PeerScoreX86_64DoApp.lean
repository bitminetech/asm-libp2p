import Proofs.PeerScoreX86_64OpAppMul
import Proofs.PeerScoreX86_64OpAppAdd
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

def doAppEvents (c : Call) : List Observation :=
  opAppMulEvents c ++
  opAppAddEvents c

theorem doApp (e : Boundary rights c s) (h : At c s t (c.base+586))
    (cur : Context c t)
    (in0 : low t .x0 = x) :
    ∃ u, Segment rights c.base t (doAppEvents c) u ∧ At c s u (c.base+608) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = Binary64.weighted .x86_64 x c.a.q.app c.a.q.appWeight := by
  obtain ⟨u0,r0,h0,m0,c0,s0,v0⟩ := opAppMul e h cur in0
  obtain ⟨u1,r1,h1,m1,c1,out⟩ := opAppAdd e h0 c0 s0 v0
  exact ⟨u1,r0.append r1,h1,m1.trans (m0),c1,out⟩

end Libp2p.PeerScore.X86_64
