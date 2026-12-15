import Proofs.ConnProposeMuxerRISCV64Ready
noncomputable section
namespace Libp2p.ConnProposeMuxer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem copyLength (c : Call) (i n : Nat) : (copying c i n).length = 7*n + 1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [copying,ih]; omega

theorem bound (c : Call) : (events c).length ≤ 260 := by
  by_cases f : fits c.q <;> by_cases y : yamux c.q <;> by_cases m : mplex c.q <;>
    simp [events,select,prepare,f,y,m,copyLength]

theorem byteSafe {o : Observation} {a : Address} {w : Nat}
    (i n : Nat) (hi : i+n = 34) (ho : o ∈ copying c i n)
    (data : o.data = some (a,w)) : c.readable a w := by
  induction n generalizing i with
  | zero =>
    simp [copying] at ho
    subst o
    simp [event] at data
  | succ n ih =>
    rw [copying,List.mem_append] at ho
    rcases ho with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data
      all_goals obtain ⟨rfl,rfl⟩ := data
      · exact .inr ⟨rfl,i,by omega,.inl rfl⟩
      · exact .inr ⟨rfl,i,by omega,.inr rfl⟩
    exact ih (i+1) (by omega) h

theorem safe (c : Call) : Safe c := by
  intro o ho a n data
  by_cases copied : o ∈ copying c 0 34
  · exact byteSafe 0 34 rfl copied data
  unfold events select prepare at ho
  repeat' split at ho
  all_goals
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,copied,or_false,false_or] at ho
    repeat' (apply Or.elim ho <;> clear ho <;> intro ho)
    all_goals subst o; simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data
    all_goals obtain ⟨rfl,rfl⟩ := data; simp [Call.readable,Call.writable]

end Libp2p.ConnProposeMuxer.RISCV64
