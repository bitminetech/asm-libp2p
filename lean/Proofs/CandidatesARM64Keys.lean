import Models.CandidatesARM64Route
import Proofs.CandidatesARM64ScanScore
import Proofs.CandidatesARM64ScanThreshold
import Proofs.CandidatesARM64Compare
import Proofs.CandidatesARM64NewPos
import Proofs.CandidatesARM64NewNeg
import Proofs.CandidatesARM64NewPNaN
import Proofs.CandidatesARM64NewNNaN
import Proofs.CandidatesARM64OldPos
import Proofs.CandidatesARM64OldNeg
import Proofs.CandidatesARM64OldPNaN
import Proofs.CandidatesARM64OldNNaN
namespace Libp2p.Candidates.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

variable {xs : List Index} {i j : Nat}

theorem phase_append (b : Word) (s : State) (q : Request) (i j : Nat) (as bs : List (Fin 81)) :
    phase b s q i j (as ++ bs) = phase b s q i j as ++ phase b s q i j bs :=
  List.map_append

theorem newRun (e : CallBoundary b s q)
    (h : Frame b s t q m 152 i j ∧ r64 t .x6 = (q.rows i).score) (z : Data s q xs m)
    : ∃ u, Segment b t (phase b s q i j (newKey (q.rows i).score)) u ∧ Frame b s u q m 212 i j ∧ r64 u .x6 = key (-1) (q.rows i).score := by
  unfold newKey
  split
  · split
    · exact newPNaNRun e h z ‹_› ‹_›
    · exact newPosRun e h z ‹_› ‹_›
  · split
    · exact newNNaNRun e h z ‹_› ‹_›
    · exact newNegRun e h z ‹_› ‹_›

theorem oldRun (e : CallBoundary b s q)
    (h : Frame b s t q m 216 i j ∧ r64 t .x6 = key (-1) (q.rows i).score ∧ r64 t .x7 = q.floor) (z : Data s q xs m)
    : ∃ u, Segment b t (phase b s q i j (oldKey q.floor)) u ∧ Frame b s u q m 276 i j ∧ r64 u .x6 = key (-1) (q.rows i).score ∧ r64 u .x7 = key 0 q.floor := by
  unfold oldKey
  split
  · split
    · exact oldPNaNRun e h z ‹_› ‹_›
    · exact oldPosRun e h z ‹_› ‹_›
  · split
    · exact oldNNaNRun e h z ‹_› ‹_›
    · exact oldNegRun e h z ‹_› ‹_›

theorem scoreFilter (e : CallBoundary b s q) (fit : i < q.count)
    (h : Frame b s t q m 148 i j) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s q i j (scoreRoute q i)) u ∧
      Frame b s u q m (if scoreTest q i then 284 else 292) i j := by
  obtain ⟨v,a,hv⟩ := scoreRun e h z fit
  obtain ⟨w,c,hw⟩ := newRun e hv z
  obtain ⟨x,d,hx⟩ := thresholdRun e hw z
  obtain ⟨y,f,hy⟩ := oldRun e hx z
  simp only [scoreRoute, phase_append, scoreTest, decide_eq_true_eq, sufficient_key]
  by_cases cmp : key (-1) (q.rows i).score < key 0 q.floor
  · rw [if_neg (by rw [BitVec.le_def]; exact Nat.not_le.mpr cmp)]
    obtain ⟨u,g,hu⟩ := cmpOther e hy z cmp
    exact ⟨u,a.append (c.append (d.append (f.append g))),hu⟩
  · rw [if_pos (by rw [BitVec.le_def]; exact Nat.le_of_not_lt cmp)]
    obtain ⟨u,g,hu⟩ := cmpRun e hy z cmp
    exact ⟨u,a.append (c.append (d.append (f.append g))),hu⟩

end Libp2p.Candidates.ARM64
