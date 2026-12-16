import Proofs.ScoreDeliveryRISCV64Unique
import Models.ScoreDeliveryRISCV64Path
import Proofs.ScoreInvalidRISCV64Deterministic
import Proofs.IdxFindRISCV64Ops
import Proofs.ConnHandleRISCV64Registers
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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



variable {xs ys xs' ys' : Trace} {a old cap : Word}

theorem uniqueCount (l : count c p a old cap s xs t) (r : count c p a old cap s ys u) :
    xs = ys ∧ t = u := by
  obtain ⟨v,w,start,call,stop⟩ := l
  obtain ⟨v',w',start',call',stop'⟩ := r
  cases segment_unique start start' rfl
  obtain ⟨eq,rfl⟩ := ScoreInvalid.RISCV64.Counter.closed_unique call.retires call'.retires
  exact ⟨eq,segment_unique stop stop' rfl⟩

theorem uniqueFirst (l : firstRun c p s xs t) (r : firstRun c p s ys u) : xs = ys ∧ t = u := by
  unfold firstRun at l r
  split at l
  · rename_i h; rw [if_pos h] at r
    exact ⟨l.2.trans r.2.symm,l.1.trans r.1.symm⟩
  rename_i h; rw [if_neg h] at r
  obtain ⟨v,start,tail⟩ := l
  obtain ⟨v',start',tail'⟩ := r
  cases segment_unique start start' rfl
  exact uniqueCount tail tail'

theorem uniqueMesh (l : meshRun c p s xs t) (r : meshRun c p s ys u) : xs = ys ∧ t = u := by
  unfold meshRun at l r
  split at l
  · rename_i h; rw [if_pos h] at r
    obtain ⟨v,w,start,call,tail⟩ := l
    obtain ⟨v',w',start',call',tail'⟩ := r
    cases segment_unique start start' rfl
    obtain ⟨eq,rfl⟩ := uniqueCount call call'
    exact ⟨eq,segment_unique tail tail' rfl⟩
  rename_i h; rw [if_neg h] at r
  exact ⟨l.2.trans r.2.symm,l.1.trans r.1.symm⟩

theorem unique (l : Run c p s xs ys t) (r : Run c p s xs' ys' u) :
    xs = xs' ∧ ys = ys' ∧ t = u := by
  obtain ⟨v,start,left⟩ := l
  obtain ⟨v',start',right⟩ := r
  cases segment_unique start start' rfl
  by_cases h : active c.q
  · rw [if_pos h] at left right
    obtain ⟨_,_,_,_,a,b,d,g,k⟩ := left
    obtain ⟨_,_,_,_,a',b',d',g',k'⟩ := right
    cases segment_unique a a' rfl
    obtain ⟨eq,rfl⟩ := uniqueFirst b b'
    cases segment_unique d d' rfl
    obtain ⟨eq',rfl⟩ := uniqueMesh g g'
    exact ⟨eq,eq',segment_unique k k' rfl⟩
  rw [if_neg h] at left right
  exact ⟨left.2.1.trans right.2.1.symm,left.2.2.trans right.2.2.symm,left.1.trans right.1.symm⟩

end Libp2p.ScoreDelivery.RISCV64
