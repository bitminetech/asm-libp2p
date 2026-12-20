import Proofs.PeerScoreX86_64Scale
import Proofs.PeerScoreX86_64Fallback
import Proofs.PeerScoreX86_64Divide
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

def quantumEvents (c : Call) (i : Nat) :=
  scaleEvents c i ++
  (if (c.a.q.topic i).quantum = 0 then fallbackEvents c i ++ divideEvents c i
   else divideEvents c i)

theorem quantum (e : Boundary rights c s) (h : At c s t (c.base+277))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = x)
    (now : peek t.mem (c.frame+0) = c.a.q.now) :
    ∃ u, Segment rights c.base t (quantumEvents c i) u ∧ At c s u (c.base+308) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = x ∧
      u.regs.r8 = age c.a.q (c.a.q.topic i) ∧
      u.regs.rax = quanta c.a.q (c.a.q.topic i) := by
  obtain ⟨p,r,hp,mp,cp,w,b,a⟩ := scale e h hi cur in2 now
  unfold quantumEvents quanta
  by_cases zero : (c.a.q.topic i).quantum = 0
  · rw [if_pos zero] at hp ⊢
    rw [if_pos zero]
    obtain ⟨u,r1,h1,m1,c1,w1,b1,a1⟩ := fallback e hp hi cp w b
    obtain ⟨q,r2,h2,m2,c2,out⟩ := divide e h1 hi c1 w1 b1 a1 (by decide)
    exact ⟨q,r.append (r1.append r2),h2,m2.trans (m1.trans mp),c2,out⟩
  rw [if_neg zero] at hp ⊢
  rw [if_neg zero]
  have pos : 0 < (c.a.q.topic i).quantum.toNat := Nat.pos_of_ne_zero fun bad =>
    zero (BitVec.eq_of_toNat_eq bad)
  obtain ⟨q,r2,h2,m2,c2,out⟩ := divide e hp hi cp w b a pos
  exact ⟨q,r.append r2,h2,m2.trans mp,c2,out⟩

end Libp2p.PeerScore.X86_64
