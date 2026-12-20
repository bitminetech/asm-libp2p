import Proofs.PeerScoreX86_64TestSign
import Proofs.PeerScoreX86_64Half
import Proofs.PeerScoreX86_64OpHalfFloat
import Proofs.PeerScoreX86_64OpLowFloat
import Proofs.PeerScoreX86_64OpDouble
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

private theorem halfTop (y : Word) :
    ((y >>> (1 : Nat)) ||| (y &&& 1#64)).getLsbD 63 = false := by
  simp [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight]

private def High (fn : Word → Word) := ∀ (y : Word) (_top : y.getLsbD 63 = true),
    let jam := (y >>> (1 : Nat)) ||| (y &&& 1#64)
    let z := (i2f binary64 true 0 jam).1
    Binary64.add .x86_64 z z = fn y

private def Low (fn : Word → Word) := ∀ (y : Word) (_top : y.getLsbD 63 = false),
    (i2f binary64 true 0 y).1 = fn y

private theorem highRaw : High (fun y => (BehaviourPenalty.roundedCount y).1) :=
  fun y top => (BehaviourPenalty.X86_64.unsignedHigh y top).1

private theorem lowRaw : Low (fun y => (BehaviourPenalty.roundedCount y).1) :=
  BehaviourPenalty.X86_64.signedConvert_value

private theorem highValue : High Binary64.convert := highRaw
theorem lowValue : Low Binary64.convert := lowRaw

def unsignedEvents (c : Call) (i : Nat) (y : Word) :=
  testSignEvents c i ++
  (if y.getLsbD 63 = false then opLowFloatEvents c i
    else (halfEvents c i ++ opHalfFloatEvents c i) ++ opDoubleEvents c i)

theorem unsigned (e : Boundary rights c s) (h : At c s t (c.base+308))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (in2 : low t .x2 = x)
    (inr8 : t.regs.r8 = v)
    (inrax : t.regs.rax = y) :
    ∃ u, Segment rights c.base t (unsignedEvents c i y) u ∧ At c s u (c.base+341) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      low u .x2 = x ∧
      u.regs.r8 = v ∧
      low u .x0 = Binary64.convert y := by
  obtain ⟨p,r,hp,mp,cp,w,b,a⟩ := testSign e h hi cur in2 inr8 inrax
  unfold unsignedEvents
  by_cases top : y.getLsbD 63 = false
  · rw [if_pos top] at hp ⊢
    obtain ⟨u,r1,h1,m1,c1,w1,b1,a1⟩ := opLowFloat e hp hi cp w b a top
    exact ⟨u,r.append r1,h1,m1.trans mp,c1,w1,b1,a1.trans (lowValue y top)⟩
  rw [if_neg top] at hp ⊢
  have bit : y.getLsbD 63 = true := by simpa using top
  obtain ⟨u,r1,h1,m1,c1,w1,b1,a1⟩ := half e hp hi cp w b a
  obtain ⟨v,r2,h2,m2,c2,w2,b2,a2⟩ := opHalfFloat e h1 hi c1 w1 b1 a1 (halfTop y)
  obtain ⟨q,r3,h3,m3,c3,w3,b3,a3⟩ := opDouble e h2 hi c2 w2 b2 a2
  exact ⟨q,r.append ((r1.append r2).append r3),h3,m3.trans (m2.trans (m1.trans mp)),
    c3,w3,b3,a3.trans (highValue y bit)⟩

end Libp2p.PeerScore.X86_64
