import Proofs.FanoutListRISCV64BoardScanStart
import Proofs.FanoutListRISCV64BoardScanCheck
import Proofs.FanoutListRISCV64BoardFilter
import Proofs.FanoutListRISCV64BoardScanNext
import Proofs.FanoutListRISCV64BoardScanEmit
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

theorem scan (e : Boundary c p s) (le : i ≤ c.q.count) :
    ∃ t, Segment c.base c.caller s (rounds c i) t ∧
      Frame c p s t 2 i (selected c.q i).length ∧ Data c p s t (selected c.q i) := by
  induction i with
  | zero =>
    simpa only [rounds, selected_zero, List.length_nil] using startRun e
  | succ i ih =>
    have fit : i < c.q.count := le
    obtain ⟨t,prior,frame,z⟩ := ih (Nat.le_of_lt fit)
    obtain ⟨v,check,hv,zv⟩ := checkRun e frame z (word_lt fit e.valid.capacity)
    obtain ⟨w,test,hw,zw⟩ := statusFilter e fit hv zv
    rw [rounds,selected_step]
    unfold visit
    simp only [accepted] at hw
    by_cases take : accepts c.q (c.q.rows i)
    · simp only [if_pos take] at hw ⊢
      have room := Nat.lt_of_le_of_lt (selected_bound c.q i) fit
      obtain ⟨u,emit,hu,zu⟩ := emitRun e hw zw rfl room fit
      obtain ⟨x,advance,hx,data⟩ := nextRun e hu zu
      refine ⟨x,prior.append (check.append (test.append (emit.append advance))),?_,data⟩
      simpa only [List.length_append,List.length_cons,List.length_nil] using hx
    · simp only [if_neg take] at hw ⊢
      obtain ⟨u,advance,hu,data⟩ := nextRun e hw zw
      exact ⟨u,prior.append (check.append (test.append advance)),hu,data⟩

end Libp2p.Candidates.RISCV64.OnBoard
