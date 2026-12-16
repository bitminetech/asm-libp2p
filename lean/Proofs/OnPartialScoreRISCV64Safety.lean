import Requirements.OnPartialScoreRISCV64Equal
import Proofs.OnPartialScoreRISCV64Changes
noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)


theorem startSafe (c : Call) : Permitted c (startPath c) := by
  intro o ho a n data
  simp only [startPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,ok0 c⟩
  · exact .inr ⟨rfl,ok16 c⟩
  · exact .inr ⟨rfl,ok24 c⟩
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩

theorem checkSafe (c : Call) (lt : index c.q < c.q.peers.count) : Permitted c (checkPath c) := by
  intro o ho a n data
  simp only [checkPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inr ⟨lt,rfl⟩))))⟩

theorem findSafe (c : Call) : Permitted c (findPath c) := by
  intro o ho a n data
  simp only [findPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,ok40 c⟩

theorem inspectSafe (c : Call) : Permitted c (inspectPath c) := by
  intro o ho a n data
  simp only [inspectPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,ok48 c⟩

theorem prepareSafe (c : Call) : Permitted c (preparePath c) := by
  intro o ho a n data
  simp only [preparePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,ok16 c⟩
  · exact .inr ⟨rfl,ok24 c⟩
  · exact .inl ⟨rfl,.inr (.inr (.inl rfl))⟩
  · exact .inr ⟨rfl,ok56 c⟩

theorem deliverSafe (c : Call) : Permitted c (deliverPath c) := by
  intro o ho a n data
  simp only [deliverPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem resumeSafe (c : Call) : Permitted c (resumePath c) := by
  intro o ho a n data
  simp only [resumePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem invalidSafe (c : Call) : Permitted c (invalidPath c) := by
  intro o ho a n data
  simp only [invalidPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem exitSafe (c : Call) : Permitted c (exitPath c) := by
  intro o ho a n data
  simp only [exitPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,ok0 c⟩

theorem safe (c : Call) : Safe c :=
  ⟨startSafe c,checkSafe c,findSafe c,inspectSafe c,prepareSafe c,deliverSafe c,resumeSafe c,invalidSafe c,exitSafe c⟩

end Libp2p.OnPartialScore.RISCV64
