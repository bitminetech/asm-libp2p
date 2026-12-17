import Proofs.CandidatesARM64Keys
import Proofs.CandidatesARM64ScanStatus
import Proofs.CandidatesARM64ScanFlag
import Proofs.CandidatesARM64ScanStream
import Proofs.CandidatesARM64ScanOutbound
import Proofs.CandidatesARM64ScanRequire
import Proofs.CandidatesARM64ScanMember
import Proofs.CandidatesARM64ScanRefuse
import Proofs.CandidatesARM64ScanBackoff
import Proofs.CandidatesARM64ScanTime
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

theorem timeFilter (e : CallBoundary b s q) (fit : i < q.count)
    (h : Frame b s t q m 132 i j) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s q i j (timeRoute q i)) u ∧
      Frame b s u q m (if timeTest q i then 284 else 292) i j := by
  by_cases branch : ¬q.now < (q.rows i).backoff
  · simp only [timeTest, timeRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv⟩ := timeRun e h z branch fit
    obtain ⟨u,c,hu⟩ := scoreFilter e fit hv z
    exact ⟨u,a.append c,hu⟩
  · simp only [timeTest, timeRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv⟩ := timeOther e h z branch fit
    exact ⟨v,a,hv⟩

theorem backoffFilter (e : CallBoundary b s q) (fit : i < q.count)
    (h : Frame b s t q m 124 i j ∧ r64 t .x7 = q.refuse) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s q i j (backoffRoute q i)) u ∧
      Frame b s u q m (if backoffTest q i then 284 else 292) i j := by
  by_cases branch : q.refuse &&& 256 = 0
  · simp only [backoffTest, backoffRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv⟩ := backoffRun e h z branch
    obtain ⟨u,c,hu⟩ := scoreFilter e fit hv z
    exact ⟨u,a.append c,hu⟩
  · simp only [backoffTest, backoffRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv⟩ := backoffOther e h z branch
    rw [phase_append]
    obtain ⟨u,c,hu⟩ := timeFilter e fit hv z
    exact ⟨u,a.append c,hu⟩

theorem refuseFilter (e : CallBoundary b s q) (fit : i < q.count)
    (h : Frame b s t q m 108 i j ∧ r64 t .x6 = (q.rows i).membership) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s q i j (refuseRoute q i)) u ∧
      Frame b s u q m (if refuseTest q i then 284 else 292) i j := by
  by_cases branch : (q.rows i).membership &&& (q.refuse &&& 255) = 0
  · simp only [refuseTest, refuseRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv⟩ := refuseRun e h z branch
    obtain ⟨u,c,hu⟩ := backoffFilter e fit hv z
    exact ⟨u,a.append c,hu⟩
  · simp only [refuseTest, refuseRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv⟩ := refuseOther e h z branch
    exact ⟨v,a,hv⟩

theorem memberFilter (e : CallBoundary b s q) (fit : i < q.count)
    (h : Frame b s t q m 80 i j) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s q i j (memberRoute q i)) u ∧
      Frame b s u q m (if memberTest q i then 284 else 292) i j := by
  by_cases branch : (q.rows i).membership &&& ((q.need ||| 1) &&& 255) = ((q.need ||| 1) &&& 255)
  · simp only [memberTest, memberRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv⟩ := memberRun e h z branch fit
    obtain ⟨u,c,hu⟩ := refuseFilter e fit hv z
    exact ⟨u,a.append c,hu⟩
  · simp only [memberTest, memberRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv⟩ := memberOther e h z branch fit
    exact ⟨v,a,hv⟩

theorem requireFilter (e : CallBoundary b s q) (fit : i < q.count)
    (h : Frame b s t q m 72 i j ∧ r64 t .x6 = (q.rows i).flags) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s q i j (requireRoute q i)) u ∧
      Frame b s u q m (if requireTest q i then 284 else 292) i j := by
  by_cases branch : (q.rows i).flags &&& 1 ≠ 0
  · simp only [requireTest, requireRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv⟩ := requireRun e h z branch
    obtain ⟨u,c,hu⟩ := memberFilter e fit hv z
    exact ⟨u,a.append c,hu⟩
  · simp only [requireTest, requireRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv⟩ := requireOther e h z branch
    exact ⟨v,a,hv⟩

theorem outboundFilter (e : CallBoundary b s q) (fit : i < q.count)
    (h : Frame b s t q m 60 i j ∧ r64 t .x6 = (q.rows i).flags) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s q i j (outboundRoute q i)) u ∧
      Frame b s u q m (if outboundTest q i then 284 else 292) i j := by
  by_cases branch : q.need &&& 512 = 0
  · simp only [outboundTest, outboundRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv⟩ := outboundRun e h z branch
    obtain ⟨u,c,hu⟩ := memberFilter e fit hv z
    exact ⟨u,a.append c,hu⟩
  · simp only [outboundTest, outboundRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv⟩ := outboundOther e h z branch
    rw [phase_append]
    obtain ⟨u,c,hu⟩ := requireFilter e fit hv z
    exact ⟨u,a.append c,hu⟩

theorem streamFilter (e : CallBoundary b s q) (fit : i < q.count)
    (h : Frame b s t q m 44 i j ∧ r64 t .x6 = (q.rows i).flags) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s q i j (streamRoute q i)) u ∧
      Frame b s u q m (if streamTest q i then 284 else 292) i j := by
  by_cases branch : (q.rows i).stream ≠ -1
  · simp only [streamTest, streamRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv⟩ := streamRun e h z branch fit
    obtain ⟨u,c,hu⟩ := outboundFilter e fit hv z
    exact ⟨u,a.append c,hu⟩
  · simp only [streamTest, streamRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv⟩ := streamOther e h z branch fit
    exact ⟨v,a,hv⟩

theorem flagFilter (e : CallBoundary b s q) (fit : i < q.count)
    (h : Frame b s t q m 32 i j) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s q i j (flagRoute q i)) u ∧
      Frame b s u q m (if flagTest q i then 284 else 292) i j := by
  by_cases branch : (q.rows i).flags &&& 2 ≠ 0
  · simp only [flagTest, flagRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv⟩ := flagRun e h z branch fit
    obtain ⟨u,c,hu⟩ := streamFilter e fit hv z
    exact ⟨u,a.append c,hu⟩
  · simp only [flagTest, flagRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv⟩ := flagOther e h z branch fit
    exact ⟨v,a,hv⟩

theorem statusFilter (e : CallBoundary b s q) (fit : i < q.count)
    (h : Frame b s t q m 20 i j) (z : Data s q xs m) :
    ∃ u, Segment b t (phase b s q i j (statusRoute q i)) u ∧
      Frame b s u q m (if statusTest q i then 284 else 292) i j := by
  by_cases branch : (q.rows i).state = 1
  · simp only [statusTest, statusRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv⟩ := statusRun e h z branch fit
    obtain ⟨u,c,hu⟩ := flagFilter e fit hv z
    exact ⟨u,a.append c,hu⟩
  · simp only [statusTest, statusRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv⟩ := statusOther e h z branch fit
    exact ⟨v,a,hv⟩


theorem accepted (q : Request) (i : Nat) :
    statusTest q i = true ↔ accepts q (q.rows i) := by
  have time : (¬ q.now < (q.rows i).backoff) ↔ (q.rows i).backoff ≤ q.now := by
    simp only [BitVec.lt_def,BitVec.le_def,Nat.not_lt]
  simp only [accepts,ready,statusTest,flagTest,streamTest,outboundTest,requireTest,
    memberTest,refuseTest,backoffTest,timeTest,scoreTest,time,
    decide_eq_true_eq,Bool.false_eq_true]
  grind

end Libp2p.Candidates.ARM64
