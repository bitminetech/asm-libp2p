import Proofs.OnTopicParamsRISCV64Unique
import Proofs.OnTopicParamsRISCV64Verify
noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




private theorem scanFetch {x y : TopicGet.Scan.RISCV64.Encoding}
    (same : TopicGet.Scan.RISCV64.Encoding.fetchResult x = TopicGet.Scan.RISCV64.Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [TopicGet.Scan.RISCV64.Encoding.fetchResult]

theorem scan_unique {b stop : Address} {safe} {xs ys : List TopicGet.Scan.RISCV64.Observation}
    (h : TopicGet.Scan.RISCV64.ClosedExecution b stop safe s xs t)
    (g : TopicGet.Scan.RISCV64.ClosedExecution b stop safe s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next step rest ih =>
    cases g with
    | done => simp at len
    | next step' tail' =>
      obtain ⟨a,_,_,_,f,d,r,_⟩ := (step [] (by simp)).site
      obtain ⟨a',_,_,_,f',d',r',_⟩ := (step' [] (by simp)).site
      have sameEncoding : a.encoding = a'.encoding :=
        scanFetch (EStateM.Result.ok.inj (f.symm.trans f')).1
      rw [sameEncoding] at d r
      have sameInstr := (EStateM.Result.ok.inj (d.symm.trans d')).1
      rw [sameInstr] at r
      have sameState := (EStateM.Result.ok.inj (r.symm.trans r')).2
      simp only [VarintLength.RISCV64.applyPeerWrites,List.foldl_nil] at sameState
      cases sameState
      exact ih tail' (Nat.succ.inj len)

theorem unique (l : Run c p s t) (r : Run c p s u) : t = u := by
  obtain ⟨x,h₁,h₂⟩ := l
  obtain ⟨y,g₁,g₂⟩ := r
  have same := scan_unique h₁ g₁ rfl
  subst y
  exact segment_unique h₂ g₂ rfl

theorem copyLength (c : Call) (row : Word) (j n : Nat) :
    (copies c row j n).length = 6*n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [copies,List.length_append,ih]
    simp [copyTrace]
    omega

theorem walkLength (c : Call) (row : Word) (rows : List Entry) :
    (walk c row rows).length ≤ 6 * rows.length + 345 := by
  induction rows generalizing row with
  | nil => simp [walk]
  | cons e es ih =>
    rw [walk]
    have h := ih (row+456)
    split <;> simp [copyLength,markTrace,tailTrace] <;> omega

end Libp2p.OnTopicParams.RISCV64
