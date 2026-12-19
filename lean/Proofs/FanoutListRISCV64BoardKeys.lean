import Models.CandidatesRISCV64Route
import Proofs.FanoutListRISCV64BoardScanScore
import Proofs.FanoutListRISCV64BoardScanThreshold
import Proofs.FanoutListRISCV64BoardScanCmp
import Proofs.FanoutListRISCV64BoardScanNewPos
import Proofs.FanoutListRISCV64BoardScanNewNeg
import Proofs.FanoutListRISCV64BoardScanNewPNaN
import Proofs.FanoutListRISCV64BoardScanNewNNaN
import Proofs.FanoutListRISCV64BoardScanOldPos
import Proofs.FanoutListRISCV64BoardScanOldNeg
import Proofs.FanoutListRISCV64BoardScanOldPNaN
import Proofs.FanoutListRISCV64BoardScanOldNNaN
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

theorem phase_append (c : Call) (i j : Nat) (as bs : List (Fin 80)) :
    phase c i j (as ++ bs) = phase c i j as ++ phase c i j bs :=
  List.map_append

theorem newRun (e : Boundary c p s)
    (h : Frame c p s t 34 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).score)) (z : Data c p s t xs)
    : ∃ u, Segment c.base c.caller t (phase c i j (newKey (c.q.rows i).score)) u ∧
      (Frame c p s u 50 i j ∧ u.regs.get? .x16 = some (key (-1) (c.q.rows i).score)) ∧ Data c p s u xs := by
  unfold newKey
  split
  · split
    · exact newPNaNRun e h z ‹_› ‹_›
    · exact newPosRun e h z ‹_› ‹_›
  · split
    · exact newNNaNRun e h z ‹_› ‹_›
    · exact newNegRun e h z ‹_› ‹_›

theorem oldRun (e : Boundary c p s)
    (h : Frame c p s t 51 i j ∧ t.regs.get? .x16 = some (key (-1) (c.q.rows i).score) ∧ t.regs.get? .x17 = some (c.q.floor)) (z : Data c p s t xs)
    : ∃ u, Segment c.base c.caller t (phase c i j (oldKey c.q.floor)) u ∧
      (Frame c p s u 67 i j ∧ u.regs.get? .x16 = some (key (-1) (c.q.rows i).score) ∧ u.regs.get? .x17 = some (key 0 c.q.floor)) ∧ Data c p s u xs := by
  unfold oldKey
  split
  · split
    · exact oldPNaNRun e h z ‹_› ‹_›
    · exact oldPosRun e h z ‹_› ‹_›
  · split
    · exact oldNNaNRun e h z ‹_› ‹_›
    · exact oldNegRun e h z ‹_› ‹_›

theorem scoreFilter (e : Boundary c p s) (fit : i < c.q.count)
    (h : Frame c p s t 33 i j) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i j (scoreRoute c.q i)) u ∧
      Frame c p s u (if scoreTest c.q i then 68 else 72) i j ∧ Data c p s u xs := by
  obtain ⟨v,a,hv,zv⟩ := scoreRun e h z fit
  obtain ⟨w,leg,hw,zw⟩ := newRun e hv zv
  obtain ⟨x,d,hx,zx⟩ := thresholdRun e hw zw
  obtain ⟨y,f,hy,zy⟩ := oldRun e hx zx
  simp only [scoreRoute, phase_append, scoreTest, decide_eq_true_eq, sufficient_key]
  by_cases cmp : key (-1) (c.q.rows i).score < key 0 c.q.floor
  · rw [if_neg (by rw [BitVec.le_def]; exact Nat.not_le.mpr cmp)]
    obtain ⟨u,g,hu,zu⟩ := cmpOther e hy zy (fun h => h cmp)
    exact ⟨u,a.append (leg.append (d.append (f.append g))),hu,zu⟩
  · rw [if_pos (by rw [BitVec.le_def]; exact Nat.le_of_not_lt cmp)]
    obtain ⟨u,g,hu,zu⟩ := cmpRun e hy zy cmp
    exact ⟨u,a.append (leg.append (d.append (f.append g))),hu,zu⟩

end Libp2p.Candidates.RISCV64.OnBoard
