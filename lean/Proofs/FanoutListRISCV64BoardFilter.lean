import Proofs.FanoutListRISCV64BoardKeys
import Proofs.FanoutListRISCV64BoardScanStatus
import Proofs.FanoutListRISCV64BoardScanFlag
import Proofs.FanoutListRISCV64BoardScanStream
import Proofs.FanoutListRISCV64BoardScanOutbound
import Proofs.FanoutListRISCV64BoardScanRequire
import Proofs.FanoutListRISCV64BoardScanMember
import Proofs.FanoutListRISCV64BoardScanRefuse
import Proofs.FanoutListRISCV64BoardScanBackoff
import Proofs.FanoutListRISCV64BoardScanTime
noncomputable section
namespace Libp2p.Candidates.RISCV64.OnBoard
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {xs : List Index} {k l : Nat} {v : Index}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

variable {i j : Nat}

theorem timeFilter (e : Boundary c p s) (fit : i < c.q.count)
    (h : Frame c p s t 30 i j) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j (timeRoute c.q i)) u ∧
      Frame c p s u (if timeTest c.q i then 68 else 72) i j ∧ Data c p s u xs := by
  by_cases branch : ¬c.q.now < (c.q.rows i).backoff
  · simp only [timeTest, timeRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv,zv⟩ := timeRun e h z branch fit
    obtain ⟨u,leg,hu,zu⟩ := scoreFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩
  · simp only [timeTest, timeRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv,zv⟩ := timeOther e h z branch fit
    exact ⟨v,a,hv,zv⟩

theorem backoffFilter (e : Boundary c p s) (fit : i < c.q.count)
    (h : Frame c p s t 28 i j ∧ t.regs.get? .x17 = some (c.q.refuse)) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j (backoffRoute c.q i)) u ∧
      Frame c p s u (if backoffTest c.q i then 68 else 72) i j ∧ Data c p s u xs := by
  by_cases branch : c.q.refuse &&& 256 = 0
  · simp only [backoffTest, backoffRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv,zv⟩ := backoffRun e h z branch
    obtain ⟨u,leg,hu,zu⟩ := scoreFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩
  · simp only [backoffTest, backoffRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv,zv⟩ := backoffOther e h z branch
    rw [phase_append]
    obtain ⟨u,leg,hu,zu⟩ := timeFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩

theorem refuseFilter (e : Boundary c p s) (fit : i < c.q.count)
    (h : Frame c p s t 24 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).membership)) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j (refuseRoute c.q i)) u ∧
      Frame c p s u (if refuseTest c.q i then 68 else 72) i j ∧ Data c p s u xs := by
  by_cases branch : (c.q.rows i).membership &&& (c.q.refuse &&& 255) = 0
  · simp only [refuseTest, refuseRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv,zv⟩ := refuseRun e h z branch
    obtain ⟨u,leg,hu,zu⟩ := backoffFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩
  · simp only [refuseTest, refuseRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv,zv⟩ := refuseOther e h z branch
    exact ⟨v,a,hv,zv⟩

theorem memberFilter (e : Boundary c p s) (fit : i < c.q.count)
    (h : Frame c p s t 18 i j) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j (memberRoute c.q i)) u ∧
      Frame c p s u (if memberTest c.q i then 68 else 72) i j ∧ Data c p s u xs := by
  by_cases branch : (c.q.rows i).membership &&& ((c.q.need ||| 1) &&& 255) = ((c.q.need ||| 1) &&& 255)
  · simp only [memberTest, memberRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv,zv⟩ := memberRun e h z branch fit
    obtain ⟨u,leg,hu,zu⟩ := refuseFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩
  · simp only [memberTest, memberRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv,zv⟩ := memberOther e h z branch fit
    exact ⟨v,a,hv,zv⟩

theorem requireFilter (e : Boundary c p s) (fit : i < c.q.count)
    (h : Frame c p s t 16 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).flags)) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j (requireRoute c.q i)) u ∧
      Frame c p s u (if requireTest c.q i then 68 else 72) i j ∧ Data c p s u xs := by
  by_cases branch : (c.q.rows i).flags &&& 1 ≠ 0
  · simp only [requireTest, requireRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv,zv⟩ := requireRun e h z branch
    obtain ⟨u,leg,hu,zu⟩ := memberFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩
  · simp only [requireTest, requireRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv,zv⟩ := requireOther e h z branch
    exact ⟨v,a,hv,zv⟩

theorem outboundFilter (e : Boundary c p s) (fit : i < c.q.count)
    (h : Frame c p s t 13 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).flags)) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j (outboundRoute c.q i)) u ∧
      Frame c p s u (if outboundTest c.q i then 68 else 72) i j ∧ Data c p s u xs := by
  by_cases branch : c.q.need &&& 512 = 0
  · simp only [outboundTest, outboundRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv,zv⟩ := outboundRun e h z branch
    obtain ⟨u,leg,hu,zu⟩ := memberFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩
  · simp only [outboundTest, outboundRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv,zv⟩ := outboundOther e h z branch
    rw [phase_append]
    obtain ⟨u,leg,hu,zu⟩ := requireFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩

theorem streamFilter (e : Boundary c p s) (fit : i < c.q.count)
    (h : Frame c p s t 10 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).flags)) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j (streamRoute c.q i)) u ∧
      Frame c p s u (if streamTest c.q i then 68 else 72) i j ∧ Data c p s u xs := by
  by_cases branch : (c.q.rows i).stream ≠ -1
  · simp only [streamTest, streamRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv,zv⟩ := streamRun e h z branch fit
    obtain ⟨u,leg,hu,zu⟩ := outboundFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩
  · simp only [streamTest, streamRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv,zv⟩ := streamOther e h z branch fit
    exact ⟨v,a,hv,zv⟩

theorem flagFilter (e : Boundary c p s) (fit : i < c.q.count)
    (h : Frame c p s t 7 i j) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j (flagRoute c.q i)) u ∧
      Frame c p s u (if flagTest c.q i then 68 else 72) i j ∧ Data c p s u xs := by
  by_cases branch : (c.q.rows i).flags &&& 2 ≠ 0
  · simp only [flagTest, flagRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv,zv⟩ := flagRun e h z branch fit
    obtain ⟨u,leg,hu,zu⟩ := streamFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩
  · simp only [flagTest, flagRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv,zv⟩ := flagOther e h z branch fit
    exact ⟨v,a,hv,zv⟩

theorem statusFilter (e : Boundary c p s) (fit : i < c.q.count)
    (h : Frame c p s t 4 i j) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j (statusRoute c.q i)) u ∧
      Frame c p s u (if statusTest c.q i then 68 else 72) i j ∧ Data c p s u xs := by
  by_cases branch : (c.q.rows i).state = 1
  · simp only [statusTest, statusRoute, if_pos branch, phase_append]
    obtain ⟨v,a,hv,zv⟩ := statusRun e h z branch fit
    obtain ⟨u,leg,hu,zu⟩ := flagFilter e fit hv zv
    exact ⟨u,a.append leg,hu,zu⟩
  · simp only [statusTest, statusRoute, if_neg branch, List.append_nil, Bool.false_eq_true, if_false]
    obtain ⟨v,a,hv,zv⟩ := statusOther e h z branch fit
    exact ⟨v,a,hv,zv⟩


theorem accepted (q : Request) (i : Nat) :
    statusTest q i = true ↔ accepts q (q.rows i) := by
  have time : (¬ q.now < (q.rows i).backoff) ↔ (q.rows i).backoff ≤ q.now := by
    simp only [BitVec.lt_def,BitVec.le_def,Nat.not_lt]
  simp only [accepts,ready,statusTest,flagTest,streamTest,outboundTest,requireTest,
    memberTest,refuseTest,backoffTest,timeTest,scoreTest,time,
    decide_eq_true_eq,Bool.false_eq_true]
  grind

end Libp2p.Candidates.RISCV64.OnBoard
