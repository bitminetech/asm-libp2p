import Proofs.PeerScoreX86_64OpCapRead
import Proofs.PeerScoreX86_64OpCapEq
import Proofs.PeerScoreX86_64OpCapLt
import Proofs.PeerScoreX86_64OpCapGt
import Proofs.PeerScoreX86_64OpCapUnord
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

def minCapEvents (c : Call) (x : Word) : List Observation :=
  opCapReadEvents c ++
    match fcmp binary64 x c.a.q.cap with
    | .eq => opCapEqEvents c
    | .lt => opCapLtEvents c
    | .gt => opCapGtEvents c
    | .unord => opCapUnordEvents c

theorem minCap (e : Boundary rights c s) (h : At c s t (c.base+553))
    (cur : Context c t)
    (in0 : low t .x0 = x) :
    ∃ u, Segment rights c.base t (minCapEvents c x) u ∧ At c s u (c.base+586) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = Binary64.minimum .x86_64 x c.a.q.cap := by
  obtain ⟨p,r,hp,mp,cp,lhs,rhs,fl⟩ := opCapRead e h cur in0
  unfold minCapEvents
  cases order : fcmp binary64 x c.a.q.cap with
  | eq =>
    obtain ⟨u,run,hu,mu,cu,out⟩ := opCapEq e hp cp lhs rhs fl order
    exact ⟨u,r.append run,hu,mu.trans mp,cu,out⟩
  | lt =>
    obtain ⟨u,run,hu,mu,cu,out⟩ := opCapLt e hp cp lhs rhs fl order
    exact ⟨u,r.append run,hu,mu.trans mp,cu,out⟩
  | gt =>
    obtain ⟨u,run,hu,mu,cu,out⟩ := opCapGt e hp cp lhs rhs fl order
    exact ⟨u,r.append run,hu,mu.trans mp,cu,out⟩
  | unord =>
    obtain ⟨u,run,hu,mu,cu,out⟩ := opCapUnord e hp cp lhs rhs fl order
    exact ⟨u,r.append run,hu,mu.trans mp,cu,out⟩

end Libp2p.PeerScore.X86_64
