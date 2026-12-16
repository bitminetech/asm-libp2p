import Requirements.YamuxStreamRISCV64Equal
import Proofs.YamuxStreamRISCV64Rows
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


theorem firstSafe (e : Boundary c p s) : Permitted c (firstPath c) := by
  intro o ho a n data
  simp only [firstPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,ok0 c⟩
  · exact .inr ⟨rfl,ok16 c⟩
  · exact .inr ⟨rfl,ok24 c⟩
  · exact .inr ⟨rfl,ok32 c⟩
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩
  · exact .inr ⟨rfl,ok64 c⟩
  · exact .inl ⟨rfl,.inl (connW e 1520 (by decide) (by decide))⟩
  · exact .inr ⟨rfl,ok40 c⟩
  · exact .inl ⟨rfl,.inr (.inr (.inl rfl))⟩
  · exact .inr ⟨rfl,ok48 c⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (rfl)))⟩
  · exact .inr ⟨rfl,ok56 c⟩

theorem branchSafe (_e : Boundary c p s) : Permitted c (branchPath c) := by
  intro o ho a n data
  simp only [branchPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (ok32 c)⟩
  · exact .inl ⟨rfl,.inl (outputW c)⟩
  · exact .inl ⟨rfl,.inl (ok56 c)⟩

theorem checkSafe (_e : Boundary c p s) : Permitted c (checkPath c) := by
  intro o ho a n data
  simp only [checkPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem otherSafe (_e : Boundary c p s) : Permitted c (otherPath c) := by
  intro o ho a n data
  simp only [otherPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,ok56 c⟩
  · exact .inl ⟨rfl,.inl (ok16 c)⟩

theorem resumeOtherSafe (_e : Boundary c p s) : Permitted c (resumeOtherPath c) := by
  intro o ho a n data
  simp only [resumeOtherPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem duplicateSafe (_e : Boundary c p s) : Permitted c (duplicatePath c) := by
  intro o ho a n data
  simp only [duplicatePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem paritySafe (e : Boundary c p s) : Permitted c (parityPath c) := by
  intro o ho a n data
  simp only [parityPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (ok64 c)⟩
  · exact .inl ⟨rfl,.inl (connW e 8 (by decide) (by decide))⟩
  · exact .inl ⟨rfl,.inl (ok48 c)⟩

theorem backlogSafe (e : Boundary c p s) : Permitted c (backlogPath c) := by
  intro o ho a n data
  simp only [backlogPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (connW e 1536 (by decide) (by decide))⟩

theorem makeSafe (_e : Boundary c p s) : Permitted c (makePath c) := by
  intro o ho a n data
  simp only [makePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,ok72 c⟩
  · exact .inl ⟨rfl,.inl (ok16 c)⟩
  · exact .inl ⟨rfl,.inl (ok24 c)⟩
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩
  · exact .inr ⟨rfl,ok40 c⟩

theorem testNewSafe (_e : Boundary c p s) : Permitted c (testNewPath c) := by
  intro o ho a n data
  simp only [testNewPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (ok32 c)⟩
  · exact .inl ⟨rfl,.inl (outputW c)⟩

theorem ackSafe (e : Boundary c p s) (nz : StreamNew.slot c.q.stream ≠ 0) : Permitted c (ackPath c) := by
  intro o ho a n data
  simp only [ackPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (ok16 c)⟩
  · exact .inr ⟨rfl,rowW e nz 24 (by decide) (by decide)⟩
  · exact .inl ⟨rfl,.inl (ok64 c)⟩
  · exact .inl ⟨rfl,.inl (ok72 c)⟩
  · exact .inr ⟨rfl,connW e 1536 (by decide) (by decide)⟩

theorem resetSafe (_e : Boundary c p s) : Permitted c (resetPath c) := by
  intro o ho a n data
  simp only [resetPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (ok64 c)⟩

theorem resumeResetSafe (_e : Boundary c p s) : Permitted c (resumeResetPath c) := by
  intro o ho a n data
  simp only [resumeResetPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem rejectSafe (_e : Boundary c p s) : Permitted c (rejectPath c) := by
  intro o ho a n data
  simp only [rejectPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,outputW c⟩

theorem exitSafe (_e : Boundary c p s) : Permitted c (exitPath c) := by
  intro o ho a n data
  simp only [exitPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (ok0 c)⟩

theorem safe (e : Boundary c p s) : Safe c :=
  ⟨firstSafe e,
    branchSafe e,
    checkSafe e,
    otherSafe e,
    resumeOtherSafe e,
    duplicateSafe e,
    paritySafe e,
    backlogSafe e,
    makeSafe e,
    testNewSafe e,
    ackSafe e,
    resetSafe e,
    resumeResetSafe e,
    rejectSafe e,
    exitSafe e⟩

end Libp2p.YamuxStream.RISCV64
