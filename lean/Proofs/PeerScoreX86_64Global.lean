import Proofs.PeerScoreX86_64TestCap
import Proofs.PeerScoreX86_64MinCap
import Proofs.PeerScoreX86_64DoApp
import Proofs.PeerScoreX86_64CompareCount
import Proofs.PeerScoreX86_64Difference
import Proofs.PeerScoreX86_64OpCountFloat
import Proofs.PeerScoreX86_64Unsigned
import Proofs.PeerScoreX86_64DoExcess
import Proofs.PeerScoreX86_64TestPenalty
import Proofs.PeerScoreX86_64DoPenalty
import Proofs.PeerScoreX86_64Finish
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

def appEvents (c : Call) (x : Word) :=
  testCapEvents c ++ (if Binary64.less .x86_64 0 c.a.q.cap then minCapEvents c x else []) ++
    doAppEvents c

theorem applyApp (e : Boundary rights c s) (h : At c s t (c.base+528))
    (cur : Context c t)
    (total : peek t.mem (c.frame+32) = x) :
    ∃ u, Segment rights c.base t (appEvents c x) u ∧ At c s u (c.base+608) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = application .x86_64 c.a.q x := by
  obtain ⟨p,r,hp,mp,cp,w,_,_⟩ := testCap e h cur total
  unfold appEvents application
  by_cases use : Binary64.less .x86_64 0 c.a.q.cap = true
  · rw [if_pos use] at hp
    rw [if_pos use,if_pos use]
    obtain ⟨u,r1,h1,m1,c1,z⟩ := minCap e hp cp w
    obtain ⟨q,r2,h2,m2,c2,out⟩ := doApp e h1 c1 z
    exact ⟨q,(r.append r1).append r2,h2,m2.trans (m1.trans mp),c2,out⟩
  rw [if_neg use] at hp
  rw [if_neg use,if_neg use,List.append_nil]
  obtain ⟨q,r2,h2,m2,c2,out⟩ := doApp e hp cp w
  exact ⟨q,r.append r2,h2,m2.trans mp,c2,out⟩

def excessEvents (c : Call) :=
  compareCountEvents c ++ (if c.a.q.ipThreshold < count c.a.q then
    differenceEvents c ++ opCountFloatEvents c ++ doExcessEvents c else [])

private theorem differenceSmall (g : Geometry c.a) (pos : c.a.q.ipThreshold < count c.a.q) :
    (count c.a.q - c.a.q.ipThreshold).getLsbD 63 = false := by
  have bound := g.countSmall
  have lt := BitVec.lt_def.mp pos
  rw [BitVec.getLsbD,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt lt))]
  exact Nat.testBit_lt_two_pow (by omega)

theorem applyExcess (e : Boundary rights c s) (h : At c s t (c.base+631))
    (cur : Context c t)
    (total : peek t.mem (c.frame+32) = x)
    (cnt : peek t.mem (c.frame+40) = count c.a.q) :
    ∃ u, Segment rights c.base t (excessEvents c) u ∧ At c s u (c.base+683) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = colocation .x86_64 c.a.q x := by
  obtain ⟨p,r,hp,mp,cp,w,a,b⟩ := compareCount e h cur total cnt
  unfold excessEvents colocation
  by_cases pos : c.a.q.ipThreshold < count c.a.q
  · rw [if_neg (fun hh => Nat.not_le_of_lt (BitVec.lt_def.mp pos) (BitVec.le_def.mp hh))] at hp
    rw [if_pos pos,if_pos pos]
    have top := differenceSmall e.geometry pos
    obtain ⟨u,r1,h1,m1,c1,w1,v⟩ := difference e hp cp w a b
    obtain ⟨q,r2,h2,m2,c2,w2,v2⟩ := opCountFloat e h1 c1 w1 v top
    have vf : low q .x1 = Binary64.convert (count c.a.q - c.a.q.ipThreshold) :=
      v2.trans (lowValue _ top)
    obtain ⟨z,r3,h3,m3,c3,out⟩ := doExcess e h2 c2 w2 vf
    exact ⟨z,r.append ((r1.append r2).append r3),h3,m3.trans (m2.trans (m1.trans mp)),c3,out⟩
  have le := BitVec.le_def.mpr (Nat.le_of_not_lt (fun hh => pos (BitVec.lt_def.mpr hh)))
  rw [if_pos le] at hp
  rw [if_neg pos,if_neg pos,List.append_nil]
  exact ⟨p,r,hp,mp,cp,w⟩

def penaltyEvents (c : Call) :=
  testPenaltyEvents c ++ (if Binary64.less .x86_64 c.a.q.behaviourThreshold c.a.q.behaviour
    then doPenaltyEvents c ++ finishEvents c else [])

theorem applyPenalty (e : Boundary rights c s) (h : At c s t (c.base+683))
    (cur : Context c t)
    (in0 : low t .x0 = x) :
    ∃ u, Segment rights c.base t (penaltyEvents c) u ∧ At c s u (c.base+737) ∧
      u.mem = t.mem ∧
      Context c u ∧
      low u .x0 = penalty .x86_64 c.a.q x := by
  obtain ⟨p,r,hp,mp,cp,w,a,b⟩ := testPenalty e h cur in0
  unfold penaltyEvents penalty
  by_cases pos : Binary64.less .x86_64 c.a.q.behaviourThreshold c.a.q.behaviour = true
  · rw [if_pos pos] at hp
    rw [if_pos pos,if_pos pos]
    obtain ⟨u,r1,h1,m1,c1,z⟩ := doPenalty e hp cp w a b
    obtain ⟨q,r2,h2,m2,c2,out⟩ := finish e h1 c1 z
    exact ⟨q,r.append (r1.append r2),h2,m2.trans (m1.trans mp),c2,out⟩
  rw [if_neg pos] at hp
  rw [if_neg pos,if_neg pos,List.append_nil]
  exact ⟨p,r,hp,mp,cp,w⟩

end Libp2p.PeerScore.X86_64
