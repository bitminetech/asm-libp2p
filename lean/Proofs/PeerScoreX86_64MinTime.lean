import Proofs.PeerScoreX86_64OpTimeRead
import Proofs.PeerScoreX86_64OpTimeEq
import Proofs.PeerScoreX86_64OpTimeLt
import Proofs.PeerScoreX86_64OpTimeGt
import Proofs.PeerScoreX86_64OpTimeUnord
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

def minTimeEvents (c : Call) (i : Nat) (x : Word) : List Observation :=
  opTimeReadEvents c i ++
    match fcmp binary64 x (c.a.q.topic i).timeCap with
    | .eq => opTimeEqEvents c i
    | .lt => opTimeLtEvents c i
    | .gt => opTimeGtEvents c i
    | .unord => opTimeUnordEvents c i

theorem minTime (e : Boundary rights c s) (h : At c s t (c.base+341))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = v)
    (inr8 : t.regs.r8 = b)
    (in0 : low t .x0 = x) :
    ∃ u, Segment rights c.base t (minTimeEvents c i x) u ∧ At c s u (c.base+371) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = v ∧
      u.regs.r8 = b ∧
      low u .x0 = Binary64.minimum .x86_64 x (c.a.q.topic i).timeCap := by
  obtain ⟨p,r,hp,mp,cp,v0,b0,lhs,rhs,fl⟩ := opTimeRead e h hi cur in2 inr8 in0
  unfold minTimeEvents
  cases order : fcmp binary64 x (c.a.q.topic i).timeCap with
  | eq =>
    obtain ⟨u,run,hu,mu,cu,out⟩ := opTimeEq e hp hi cp v0 b0 lhs rhs fl order
    exact ⟨u,r.append run,hu,mu.trans mp,cu,out⟩
  | lt =>
    obtain ⟨u,run,hu,mu,cu,out⟩ := opTimeLt e hp hi cp v0 b0 lhs rhs fl order
    exact ⟨u,r.append run,hu,mu.trans mp,cu,out⟩
  | gt =>
    obtain ⟨u,run,hu,mu,cu,out⟩ := opTimeGt e hp hi cp v0 b0 lhs rhs fl order
    exact ⟨u,r.append run,hu,mu.trans mp,cu,out⟩
  | unord =>
    obtain ⟨u,run,hu,mu,cu,out⟩ := opTimeUnord e hp hi cp v0 b0 lhs rhs fl order
    exact ⟨u,r.append run,hu,mu.trans mp,cu,out⟩

end Libp2p.PeerScore.X86_64
