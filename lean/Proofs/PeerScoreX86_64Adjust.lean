import Proofs.PeerScoreX86_64Activation
import Proofs.PeerScoreX86_64Deficit
import Proofs.PeerScoreX86_64DoDeficit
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

def adjust (t : Topic) (elapsed initial : Word) :=
  if t.activation < elapsed ∧ Binary64.less .x86_64 t.deliveries t.threshold = true then
    Binary64.weighted .x86_64 initial
      (Binary64.square .x86_64 (Binary64.sub .x86_64 t.threshold t.deliveries)) t.meshWeight
  else initial

def adjustEvents (c : Call) (i : Nat) (elapsed : Word) :=
  activationEvents c i ++
   (if elapsed ≤ (c.a.q.topic i).activation then [] else
    deficitEvents c i ++
    (if Binary64.less .x86_64 (c.a.q.topic i).deliveries (c.a.q.topic i).threshold then
       doDeficitEvents c i else []))

theorem applyDeficit (e : Boundary rights c s) (h : At c s t (c.base+385))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = x)
    (inr8 : t.regs.r8 = v) :
    ∃ u, Segment rights c.base t (adjustEvents c i v) u ∧ At c s u (c.base+431) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = adjust (c.a.q.topic i) v x := by
  obtain ⟨p,r,hp,mp,cp,w⟩ := activation e h hi cur in2 inr8
  unfold adjustEvents adjust
  by_cases le : v ≤ (c.a.q.topic i).activation
  · rw [if_pos le] at hp ⊢
    rw [if_neg (fun h => Nat.not_lt_of_ge (BitVec.le_def.mp le) (BitVec.lt_def.mp h.1)),List.append_nil]
    exact ⟨p,r,hp,mp,cp,w⟩
  rw [if_neg le] at hp ⊢
  have lt := BitVec.lt_def.mpr (Nat.lt_of_not_le (fun hh => le (BitVec.le_def.mpr hh)))
  obtain ⟨u,r1,h1,m1,c1,w1,a,b⟩ := deficit e hp hi cp w
  by_cases less : Binary64.less .x86_64 (c.a.q.topic i).deliveries (c.a.q.topic i).threshold = true
  · rw [if_pos less] at h1 ⊢
    rw [if_pos ⟨lt,less⟩]
    obtain ⟨q,r2,h2,m2,c2,out⟩ := doDeficit e h1 hi c1 w1 a b
    exact ⟨q,r.append (r1.append r2),h2,m2.trans (m1.trans mp),c2,out⟩
  rw [if_neg less] at h1 ⊢
  rw [if_neg (fun h => less h.2),List.append_nil]
  exact ⟨u,r.append r1,h1,m1.trans mp,c1,w1⟩

end Libp2p.PeerScore.X86_64
