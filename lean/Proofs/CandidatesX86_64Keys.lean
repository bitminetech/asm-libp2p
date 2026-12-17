import Models.CandidatesX86_64Route
import Proofs.CandidatesX86_64ScanScore
import Proofs.CandidatesX86_64ScanThreshold
import Proofs.CandidatesX86_64Compare
import Proofs.CandidatesX86_64NewPos
import Proofs.CandidatesX86_64NewNeg
import Proofs.CandidatesX86_64NewPNaN
import Proofs.CandidatesX86_64NewNNaN
import Proofs.CandidatesX86_64OldPos
import Proofs.CandidatesX86_64OldNeg
import Proofs.CandidatesX86_64OldPNaN
import Proofs.CandidatesX86_64OldNNaN
namespace Libp2p.Candidates.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

variable {xs : List Index} {i j : Nat}

theorem phase_append (b : Word) (s : Cpu) (q : Request) (i j : Nat) (as bs : List (Fin 86)) :
    phase b s q i j (as ++ bs) = phase b s q i j as ++ phase b s q i j bs :=
  List.map_append

theorem newRun (e : Boundary r b s q)
    (h : Frame b s t q m 183 i j ∧ t.regs.r10 = (q.rows i).score) (z : Data s q xs m)
    : ∃ u, Segment r b t (phase b s q i j (newKey (q.rows i).score)) u ∧ Frame b s u q m 263 i j ∧ u.regs.r10 = key (-1) (q.rows i).score := by
  unfold newKey
  split
  · split
    · exact newPNaNRun e h z ‹_› ‹_›
    · exact newPosRun e h z ‹_› ‹_›
  · split
    · exact newNNaNRun e h z ‹_› ‹_›
    · exact newNegRun e h z ‹_› ‹_›

theorem oldRun (e : Boundary r b s q)
    (h : Frame b s t q m 267 i j ∧ t.regs.r10 = key (-1) (q.rows i).score ∧ t.regs.r11 = q.floor) (z : Data s q xs m)
    : ∃ u, Segment r b t (phase b s q i j (oldKey q.floor)) u ∧ Frame b s u q m 347 i j ∧ u.regs.r10 = key (-1) (q.rows i).score ∧ u.regs.r11 = key 0 q.floor := by
  unfold oldKey
  split
  · split
    · exact oldPNaNRun e h z ‹_› ‹_›
    · exact oldPosRun e h z ‹_› ‹_›
  · split
    · exact oldNNaNRun e h z ‹_› ‹_›
    · exact oldNegRun e h z ‹_› ‹_›

theorem scoreFilter (e : Boundary r b s q) (fit : i < q.count)
    (h : Frame b s t q m 176 i j) (z : Data s q xs m) :
    ∃ u, Segment r b t (phase b s q i j (scoreRoute q i)) u ∧
      Frame b s u q m (if scoreTest q i then 352 else 360) i j := by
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

end Libp2p.Candidates.X86_64
