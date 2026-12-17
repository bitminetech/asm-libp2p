import Requirements.CtlIdontwantRISCV64Equal
import Proofs.CtlIdontwantRISCV64Start
import Proofs.CtlIdontwantRISCV64Search
import Proofs.CtlIdontwantRISCV64Return
import Proofs.CtlIdontwantRISCV64Flow
noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte subrange)
variable {left head : Word} {o : Response}

variable {m : Machine} {q : Request}

theorem executeBody {xs : List Round} (e : Boundary c p s) (sch : Schedule c.q xs) :
    ∃ u, Segment c.base c.caller s (openTrace c ++ xs.flatMap (roundTrace c)) u ∧
      Finished c p s u (result c p s) := by
  have z := initialReady e
  unfold Schedule at sch
  unfold openTrace result reference
  by_cases slots : c.q.slots = 0
  · have no : ¬heard c.q := fun h => h.1 slots
    simp only [no,false_and,if_false] at sch
    subst xs
    obtain ⟨u,run,done⟩ := disabled slots e
    simp only [if_pos slots,if_neg no,List.flatMap_nil,List.append_nil]
    exact ⟨u,run,done,_,_,z⟩
  rw [if_neg slots]
  by_cases cap : c.q.count < c.q.maxMessages
  · have yes : heard c.q := ⟨slots,cap⟩
    rw [if_pos cap,if_pos yes]
    obtain ⟨v,a,check⟩ := countOne slots cap e
    have zm := z.setCount (laws e)
    by_cases emptyBudget : c.q.budget = 0
    · simp only [emptyBudget,ne_eq,not_true_eq_false,and_false,if_false] at sch
      subst xs
      obtain ⟨u,d,done⟩ := depleted emptyBudget e check zm
      have noIds : selected c.q = [] := by rw [selected,emptyBudget,noBudget]
      simp only [if_pos emptyBudget,noIds,applyIDs,List.flatMap_nil,List.append_nil]
      exact ⟨u,a.append d,done,_,_,zm⟩
    rw [if_pos (show heard c.q ∧ c.q.budget ≠ 0 from ⟨yes,emptyBudget⟩)] at sch
    obtain ⟨w,d,start⟩ := available emptyBudget e check zm
    obtain ⟨x,d1,first⟩ := startParser e start zm
    obtain ⟨u,tail,done⟩ := executeSearch e (e.headBound slots) (Nat.zero_le _) first zm sch.1
    rw [if_neg emptyBudget]
    exact ⟨u,((a.append d).append d1).append tail,done⟩
  have no : ¬heard c.q := fun h => cap h.2
  simp only [no,false_and,if_false] at sch
  subst xs
  obtain ⟨u,run,done⟩ := atLimit slots cap e
  simp only [if_neg cap,if_neg no,List.flatMap_nil,List.append_nil]
  exact ⟨u,run,done,_,_,z⟩


end Libp2p.CtlIdontwant.RISCV64
