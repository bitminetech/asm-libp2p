import Proofs.PeerScoreX86_64Joined
import Proofs.PeerScoreX86_64DoTime
import Proofs.PeerScoreX86_64Adjust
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

def meshEvents (c : Call) (i : Nat) :=
  joinedEvents c i ++
   (if (c.a.q.topic i).membership &&& 2 = 0 then []
    else doTimeEvents c i ++ adjustEvents c i (age c.a.q (c.a.q.topic i)))

private theorem meshEq (q : Request) (t : Topic) :
    mesh .x86_64 q t = if t.membership &&& 2 = 0 then 0
    else adjust t (age q t) (timeInMesh .x86_64 q t) := rfl

theorem meshValue (e : Boundary rights c s) (h : At c s t (c.base+260))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (now : peek t.mem (c.frame+0) = c.a.q.now) :
    ∃ u, Segment rights c.base t (meshEvents c i) u ∧ At c s u (c.base+431) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = mesh .x86_64 c.a.q (c.a.q.topic i) := by
  obtain ⟨p,r,hp,mp,cp,w⟩ := joined e h hi cur
  unfold meshEvents
  rw [meshEq]
  by_cases absent : (c.a.q.topic i).membership &&& 2 = 0
  · rw [if_pos absent] at hp ⊢
    rw [if_pos absent,List.append_nil]
    exact ⟨p,r,hp,mp,cp,w⟩
  rw [if_neg absent] at hp ⊢
  rw [if_neg absent]
  obtain ⟨u,r1,h1,m1,c1,b,a⟩ := doTime e hp hi cp w (by rw [mp];exact now)
  obtain ⟨q,r2,h2,m2,c2,out⟩ := applyDeficit e h1 hi c1 a b
  exact ⟨q,r.append (r1.append r2),h2,m2.trans (m1.trans mp),c2,out⟩

end Libp2p.PeerScore.X86_64
