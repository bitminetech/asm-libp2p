import Proofs.SortScoreRISCV64First
import Proofs.SortScoreRISCV64Start
import Proofs.SortScoreRISCV64Pick
import Proofs.SortScoreRISCV64Prior
import Proofs.SortScoreRISCV64Shift
import Proofs.SortScoreRISCV64Put
import Proofs.SortScoreRISCV64Done
import Proofs.SortScoreRISCV64Keep
import Proofs.SortScoreRISCV64OldPNaN
import Proofs.SortScoreRISCV64OldNNaN
import Proofs.SortScoreRISCV64OldPos
import Proofs.SortScoreRISCV64OldNeg
import Proofs.SortScoreRISCV64NewPNaN
import Proofs.SortScoreRISCV64NewNNaN
import Proofs.SortScoreRISCV64NewPos
import Proofs.SortScoreRISCV64NewNeg
import Proofs.SortScoreRISCV64Flow
noncomputable section
namespace Libp2p.SortScore.RISCV64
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

variable {xs : List Peer} {k l : Nat} {v : Peer}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

variable {i j : Nat} {x y : Peer}

theorem newRun (e : Boundary c p s)
    (h : AtNew c p s t i x) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c i x (newKey (c.q.score x))) u ∧ AtPhase c p s u (.inner i i x) ∧ Data c p s u xs := by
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

theorem oldRun (e : Boundary c p s)
    (h : AtOld c p s t 36 i j x (c.q.score y)) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (phase c j y (oldKey (c.q.score y))) u ∧ AtOld c p s u 52 i j x (key 0 (c.q.score y)) ∧ Data c p s u xs := by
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

theorem advance {ph ph' : Phase} {tag : Tag} {ys : List Peer} (e : Boundary c p s)
    (step : Step c.q ph xs tag ph' ys) (h : AtPhase c p s t ph) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (slice c c.q tag) u ∧ AtPhase c p s u ph' ∧ Data c p s u ys := by
  cases step with
  | pick fit found member =>
    obtain ⟨v,one,ready,d⟩ := pickRun e h z fit found member
    obtain ⟨u,two,done,d3⟩ := newRun e ready d
    exact ⟨u,one.append two,done,d3⟩
  | first =>
    obtain ⟨u,one,done,d3⟩ := firstRun e h z
    exact ⟨u,one,done,d3⟩
  | @keep i j x y xs fit found member cmp =>
    obtain ⟨v,one,ready,d⟩ := priorRun e h z fit found member
    obtain ⟨w,two,mid,d2⟩ := oldRun (y:=y) e ready d
    have test := (compare_key _ _).mp cmp
    obtain ⟨u,three,done,d3⟩ := keepRun (y:=y) e mid d2 (BitVec.not_lt.mpr test)
    exact ⟨u,one.append (two.append three),done,d3⟩
  | @shift i j x y xs fit found member cmp =>
    obtain ⟨v,one,ready,d⟩ := priorRun e h z fit found member
    obtain ⟨w,two,mid,d2⟩ := oldRun (y:=y) e ready d
    have test := BitVec.not_le.mp (mt (compare_key _ _).mpr cmp)
    obtain ⟨u,three,done,d3⟩ := shiftRun e mid d2 fit found test
    exact ⟨u,one.append (two.append three),done,d3⟩
  | @put i j x xs fit _ =>
    obtain ⟨u,one,done,d3⟩ := putRun e h z fit
    exact ⟨u,one,done,d3⟩

theorem follow {ph : Phase} {ts : List Tag} (e : Boundary c p s) (plan : Plan c.q ph xs ts)
    (h : AtPhase c p s t ph) (z : Data c p s t xs) :
    ∃ u, Segment c.base c.caller t (ts.flatMap (slice c c.q) ++ phase c 0 0 donePath) u ∧
      Stable p s u ∧ u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧
      Data c p s u (sort c.q.score c.q.input) := by
  induction plan generalizing t with
  | @done i xs stop bound spec =>
    have ge : ¬word i < word c.q.input.length := by
      unfold word
      rw [BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨u,run,⟨st,pc,status⟩,data⟩ := doneRun e h z ge
    exact ⟨u,run,st,pc,status,spec.1 ▸ data⟩
  | next step _ ih =>
    obtain ⟨v,one,mid,d⟩ := advance e step h z
    obtain ⟨u,tail,post⟩ := ih mid d
    rw [List.flatMap_cons,List.append_assoc]
    exact ⟨u,one.append tail,post⟩

end Libp2p.SortScore.RISCV64
