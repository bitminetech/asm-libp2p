import Proofs.SortScoreARM64Begin
import Proofs.SortScoreARM64Pick
import Proofs.SortScoreARM64Prior
import Proofs.SortScoreARM64Shift
import Proofs.SortScoreARM64Put
import Proofs.SortScoreARM64Done
import Proofs.SortScoreARM64Keep
import Proofs.SortScoreARM64OldPNaN
import Proofs.SortScoreARM64OldNNaN
import Proofs.SortScoreARM64OldPos
import Proofs.SortScoreARM64OldNeg
import Proofs.SortScoreARM64NewPNaN
import Proofs.SortScoreARM64NewNNaN
import Proofs.SortScoreARM64NewPos
import Proofs.SortScoreARM64NewNeg
namespace Libp2p.SortScore.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

variable {xs : List Peer} {i j : Nat} {x y : Peer}

theorem newRun (e : CallBoundary b s q)
    (h : AtNew b s t q m i x) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s i x (newKey (q.score x))) u ∧ AtPhase b s u q m (.inner i i x) := by
  unfold newKey
  split
  next sign =>
    split
    next limit => exact newPNaNRun e h z sign limit
    next limit => exact newPosRun e h z sign limit
  next sign =>
    split
    next limit => exact newNNaNRun e h z sign limit
    next limit => exact newNegRun e h z sign limit

theorem oldRun (e : CallBoundary b s q)
    (h : AtOld b s t q m i j x (q.score y)) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s j y (oldKey (q.score y))) u ∧ AtCmp b s u q m i j x (key 0 (q.score y)) := by
  unfold oldKey
  split
  next sign =>
    split
    next limit => exact oldPNaNRun (y:=y) e h z sign limit
    next limit => exact oldPosRun (y:=y) e h z sign limit
  next sign =>
    split
    next limit => exact oldNNaNRun (y:=y) e h z sign limit
    next limit => exact oldNegRun (y:=y) e h z sign limit

theorem advance {p p' : Phase} {tag : Tag} {ys : List Peer} (e : CallBoundary b s q)
    (step : Step q p xs tag p' ys) (h : AtPhase b s t q m p) (z : Data s q xs m) :
    ∃ u n, Segment b t (slice b s q tag) u ∧ AtPhase b s u q n p' ∧ Data s q ys n := by
  cases step with
  | pick fit found member =>
    obtain ⟨v,one,ready⟩ := pickRun e h z fit found member
    obtain ⟨u,two,done⟩ := newRun e ready z
    exact ⟨u,m,one.append two,done,z⟩
  | first =>
    obtain ⟨u,one,done⟩ := firstRun e h z
    exact ⟨u,m,one,done,z⟩
  | @keep i j x y xs fit found member cmp =>
    obtain ⟨v,one,ready⟩ := priorRun e h z fit found member
    obtain ⟨w,two,mid⟩ := oldRun (y:=y) e ready z
    have test := (compare_key _ _).mp cmp
    obtain ⟨u,three,done⟩ := keepRun (y:=y) e mid z (BitVec.not_lt.mpr test)
    exact ⟨u,m,one.append (two.append three),done,z⟩
  | @shift i j x y xs fit found member cmp =>
    obtain ⟨v,one,ready⟩ := priorRun e h z fit found member
    obtain ⟨w,two,mid⟩ := oldRun (y:=y) e ready z
    have test := BitVec.not_le.mp (mt (compare_key _ _).mpr cmp)
    obtain ⟨u,three,done⟩ := shiftRun e mid z fit found test
    exact ⟨u,_,one.append (two.append three),done,Data.set e z fit y⟩
  | @put i j x xs fit _ =>
    obtain ⟨u,one,done⟩ := putRun e h z fit
    exact ⟨u,_,one,done,Data.set e z fit x⟩

theorem follow {p : Phase} {ts : List Tag} (e : CallBoundary b s q) (plan : Plan q p xs ts)
    (h : AtPhase b s t q m p) (z : Data s q xs m) :
    ∃ u, Segment b t (ts.flatMap (slice b s q) ++ phase b s 0 0 donePath) u ∧
      ptr u = 0 ∧ Preserved s u ∧ Data s q (sort q.score q.input) u.mem := by
  induction plan generalizing t m with
  | @done i xs stop bound spec =>
    have ge : ¬word i < word q.input.length := by
      unfold word
      rw [BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨u,run,status,mem,abi⟩ := doneRun e h z ge
    exact ⟨u,run,status,abi,by rw [mem,← spec.1];exact z⟩
  | next step _ ih =>
    obtain ⟨v,n,one,mid,d⟩ := advance e step h z
    obtain ⟨u,tail,post⟩ := ih mid d
    rw [List.flatMap_cons,List.append_assoc]
    exact ⟨u,one.append tail,post⟩

end Libp2p.SortScore.ARM64
