import Proofs.PeerScoreX86_64ActiveValue
import Proofs.PeerScoreX86_64StoreTotal
import Proofs.PeerScoreX86_64Lookup
import Proofs.PeerScoreX86_64GetCell
import Proofs.PeerScoreX86_64LoopCheck
import Proofs.PeerScoreX86_64Advance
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

def bodyEvents (c : Call) (i : Nat) :=
  lookupEvents c i ++ if configured c i then getCellEvents c i ++
    (activeValueEvents c i ++ storeTotalEvents c i).map Event.localStep else []

theorem body (e : Boundary rights c s) (lib : Linked rights c s) (h : At c s t (c.base+110))
    {i : Nat} (hi : i < c.a.q.topicCount) (cur : Cursor c t i) (st : StableInputs c t.mem x) :
    ∃ u, Path rights c t (bodyEvents c i) u ∧ At c s u (c.base+520) ∧
      Cursor c u i ∧ StableInputs c u.mem (topicStep .x86_64 c.a.q i x) := by
  obtain ⟨u,r1,c1,x1,br⟩ := lookup e lib h hi cur st
  unfold bodyEvents
  by_cases on : configured c i
  · rw [if_pos on] at br ⊢
    obtain ⟨p,r2,h2,c2,x2⟩ := getCell e lib br.1 hi c1 x1 br.2
    obtain ⟨v,r3,h3,m3,c3,x3⟩ := activeValue e h2 hi c2 x2.1 x2.2
    obtain ⟨q,r4,h4,m4,c4⟩ := storeTotal e h3 hi c3.toCursor x3
    refine ⟨q,r1.append (r2.append (.localSteps (r3.append r4))),h4,c4,?_,?_⟩
    · erw [m4,
      slotOther e (a:=32) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m3]; exact x2.1
    · unfold configured at on
      rw [m4,localRead]
      simp only [topicStep,if_pos on]
  rw [if_neg on] at br ⊢
  rw [List.append_nil]
  unfold configured at on
  simp only [topicStep,if_neg on]
  exact ⟨u,r1,br,c1,x1⟩

def loopEvents (c : Call) (i : Nat) : Nat → List Event
  | 0 => (loopCheckEvents c i).map Event.localStep
  | n+1 =>
    ((loopCheckEvents c i).map Event.localStep ++ bodyEvents c i ++
      (advanceEvents c i).map Event.localStep) ++ loopEvents c (i+1) n

theorem scan (e : Boundary rights c s) (lib : Linked rights c s) (h : At c s t (c.base+101))
    {i : Nat} (cur : Cursor c t i) (st : StableInputs c t.mem x)
    (n : Nat) (size : i+n = c.a.q.topicCount) :
    ∃ u, Path rights c t (loopEvents c i n) u ∧ At c s u (c.base+528) ∧
      Context c u ∧ StableInputs c u.mem (topics .x86_64 c.a.q i x n) := by
  induction n generalizing i t x with
  | zero =>
    obtain ⟨u,r1,h1,m1,c1⟩ := loopCheck e h cur
    have same : i = c.a.q.topicCount := by omega
    rw [if_neg (by rw [same];exact BitVec.lt_irrefl _)] at h1
    exact ⟨u,.localSteps r1,h1,c1.toContext,by rw [m1];exact st⟩
  | succ n ih =>
    have hi : i < c.a.q.topicCount := by omega
    have lt : word i < word c.a.q.topicCount := by
      have ht := e.geometry.topics.countBound
      unfold TopicAt.maxTopics at ht
      rw [BitVec.lt_def,wordExact _ (by omega),wordExact _ (by omega)]
      exact hi
    obtain ⟨_,r1,h1,m1,c1⟩ := loopCheck e h cur
    rw [if_pos lt] at h1
    obtain ⟨_,r2,h2,c2,x2⟩ := body e lib h1 hi c1 (x:=x) (by rw [m1];exact st)
    obtain ⟨_,r3,h3,m3,c3,j,idx,lim⟩ := advance e h2 hi c2
    obtain ⟨u,r4,h4,c4,x4⟩ := ih h3 (i:=i+1) (x:=topicStep .x86_64 c.a.q i x)
      ⟨c3,idx,j,lim⟩ (by rw [m3];exact x2) (by omega)
    exact ⟨u,(((Path.localSteps r1).append r2).append (.localSteps r3)).append r4,h4,c4,x4⟩

end Libp2p.PeerScore.X86_64
