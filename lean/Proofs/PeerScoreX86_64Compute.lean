import Proofs.PeerScoreX86_64Enter
import Proofs.PeerScoreX86_64SaveNow
import Proofs.PeerScoreX86_64InitTotal
import Proofs.PeerScoreX86_64Enabled
import Proofs.PeerScoreX86_64Disabled
import Proofs.PeerScoreX86_64Topics
import Proofs.PeerScoreX86_64Colocation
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

def computeEvents (c : Call) :=
  (enterEvents c ++ saveNowEvents c ++ initTotalEvents c ++ enabledEvents c).map Event.localStep ++
  if c.a.q.scoring = 0 then (disabledEvents c).map Event.localStep else
    startEvents c ++ loopEvents c 0 c.a.q.topicCount ++
    (appEvents c (topics .x86_64 c.a.q 0 0 c.a.q.topicCount)).map Event.localStep ++
    colocationEvents c ++ (penaltyEvents c).map Event.localStep

theorem compute (e : Boundary rights c s) (lib : Linked rights c s) :
    ∃ u, Path rights c s (computeEvents c) u ∧ At c s u (c.base+737) ∧
      Context c u ∧ low u .x0 = (reference .x86_64 c.a.q).2 := by
  obtain ⟨_,r0,h0,c0,now,peer⟩ := enter e
  obtain ⟨_,r1,h1,m1,c1,p1⟩ := saveNow e h0 c0 now peer
  obtain ⟨_,r2,h2,m2,c2,p2⟩ := initTotal e h1 c1 p1
  obtain ⟨u,r3,h3,m3,c3,p3⟩ := enabled e h2 c2 p2
  have run := Path.localSteps (c:=c) (((r0.append r1).append r2).append r3)
  by_cases off : c.a.q.scoring = 0
  · rw [if_pos off] at h3
    obtain ⟨v,r4,h4,_,c4,x4⟩ := disabled e h3 c3
    simp only [computeEvents,reference,if_pos off]
    exact ⟨v,run.append (.localSteps r4),h4,c4,x4⟩
  rw [if_neg off] at h3
  have st : StableInputs c u.mem 0 := by
    constructor
    · erw [m3,
      m2,
      slotOther e (a:=32) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m1,
      localRead]
    · rw [m3,m2,localRead]
  obtain ⟨_,r4,h4,c4,x4⟩ := start e lib h3 c3 p3 st
  obtain ⟨_,r5,h5,c5,x5⟩ := scan e lib h4 c4 x4 _ (Nat.zero_add _)
  obtain ⟨_,r6,h6,_,c6,x6⟩ := applyApp e h5 c5 x5.2
  obtain ⟨_,r7,h7,c7,x7⟩ := place e lib h6 c6 x6
  obtain ⟨v,r8,h8,_,c8,x8⟩ := applyPenalty e h7 c7 x7
  simp only [computeEvents,reference,if_neg off]
  exact ⟨v,run.append ((((r4.append r5).append (.localSteps r6)).append r7).append
    (.localSteps r8)),h8,c8,x8⟩

end Libp2p.PeerScore.X86_64
