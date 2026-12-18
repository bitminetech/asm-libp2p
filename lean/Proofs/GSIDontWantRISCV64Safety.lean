import Requirements.GSIDontWantRISCV64Equal
import Proofs.GSIDontWantRISCV64Ready
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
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


variable {cur cell count : Word} {x : Entry} {m : Machine} {n : Nat}

theorem startSafe (c : Call) : Permitted c (startPath c) := by
  intro o ho a width data
  simp only [startPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inl rfl) : c.writable (c.frame))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩

theorem thresholdSafe (c : Call) : Permitted c (thresholdPath c) := by
  intro o ho a width data
  simp only [thresholdPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inl rfl))⟩

theorem beginScanSafe (c : Call) : Permitted c (beginScanPath c) := by
  intro o ho a width data
  simp only [beginScanPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩

theorem testSafe (c : Call) : Permitted c (testPath c) := by
  intro o ho a width data
  simp only [testPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem senderSafe (c : Call) : Permitted c (senderPath c) := by
  intro o ho a width data
  simp only [senderPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩

theorem tagSafe (c : Call) (h : RowAt c p s cur cell x n m) : Permitted c (tagPath c cur) := by
  intro o ho a width data
  simp only [tagPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl h.tagR

theorem flagsSafe (c : Call) (h : RowAt c p s cur cell x n m) : Permitted c (flagsPath c cur) := by
  intro o ho a width data
  simp only [flagsPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl h.flagsR

theorem streamSafe (c : Call) (h : RowAt c p s cur cell x n m) : Permitted c (streamPath c cur) := by
  intro o ho a width data
  simp only [streamPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl h.streamR

theorem memberSafe (c : Call) (h : RowAt c p s cur cell x n m) : Permitted c (memberPath c cell) := by
  intro o ho a width data
  simp only [memberPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl h.memberR

theorem partialSafe (c : Call) : Permitted c (partialPath c) := by
  intro o ho a width data
  simp only [partialPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩

theorem sendSafe (c : Call) : Permitted c (sendPath c) := by
  intro o ho a width data
  simp only [sendPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))⟩
  · exact .inr ⟨rfl,.inr rfl⟩

theorem restoreSafe (c : Call) : Permitted c (restorePath c) := by
  intro o ho a width data
  simp only [restorePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  · exact .inl ⟨rfl,.inl (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  · exact .inl ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))⟩
  · exact .inl ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))⟩

theorem advanceSafe (c : Call) : Permitted c (advancePath c) := by
  intro o ho a width data
  simp only [advancePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩

theorem exitSafe (c : Call) : Permitted c (exitPath c) := by
  intro o ho a width data
  simp only [exitPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inl (.inl rfl) : c.writable (c.frame))⟩

theorem safeRows {xs : List Entry} (h : RowsAt c p s cur cell xs m) :
    SafeRows c cur cell xs := by
  induction xs generalizing cur cell m with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := h
    exact ⟨tagSafe c a,flagsSafe c a,streamSafe c a,memberSafe c a,ih b⟩

theorem safe (e : Boundary c p s) : Safe c :=
  ⟨startSafe c,
    thresholdSafe c,
    beginScanSafe c,
    testSafe c,
    senderSafe c,
    partialSafe c,
    sendSafe c,
    restoreSafe c,
    advanceSafe c,
    exitSafe c,fun h => safeRows (e.rows h)⟩

end Libp2p.GSIDontWant.RISCV64
