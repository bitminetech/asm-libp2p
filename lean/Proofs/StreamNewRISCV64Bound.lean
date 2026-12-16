import Proofs.StreamNewRISCV64Conclude
noncomputable section
namespace Libp2p.StreamNew.RISCV64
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



theorem initialSafe (e : Boundary c p s) : Permitted c (initial c) := by
  intro o ho a n data
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inl rfl) : c.writable (c.frame))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩
  · exact .inr ⟨rfl,connW e 1528 rfl (by decide)⟩
  · exact .inr ⟨rfl,stateW e 1312 rfl (by have := extentMin e.valid; omega)⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))⟩
  · exact .inr ⟨rfl,stateW e 1320 rfl (by have := extentMin e.valid; omega)⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))⟩

theorem testSafe (c : Call) : Permitted c (test c) := by
  intro o ho a n data
  simp only [test,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  · exact .inr ⟨rfl,outputW c⟩

theorem publishPathSafe (e : Boundary c p s) (nz : slot c.q ≠ 0) : Permitted c (publishPath c) := by
  intro o ho a n data
  simp only [publishPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩
  · exact .inr ⟨rfl,stateW e 1296 rfl (by have := extentMin e.valid; omega)⟩
  · exact .inr ⟨rfl,rowW e nz 8 rfl (by decide)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inl rfl))⟩
  · exact .inr ⟨rfl,rowW e nz 16 rfl (by decide)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (rfl)))⟩
  · exact .inr ⟨rfl,rowW e nz 24 rfl (by decide)⟩
  · exact .inr ⟨rfl,connW e 16 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 56 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 64 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 72 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 88 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 96 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 120 rfl (by decide)⟩
  · exact .inr ⟨rfl,connW e 1520 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 112 rfl (by decide)⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))⟩
  · exact .inr ⟨rfl,connW e 1520 rfl (by decide)⟩
  · exact .inr ⟨rfl,connW e 1528 rfl (by decide)⟩
  · exact .inr ⟨rfl,connW e 1528 rfl (by decide)⟩

theorem backPathSafe (e : Boundary c p s) (prev : c.q.head ≠ -1) : Permitted c (backPath c) := by
  intro o ho a n data
  simp only [backPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,previousW e prev⟩

theorem epilogueSafe (c : Call) : Permitted c (epilogue c) := by
  intro o ho a n data
  simp only [epilogue,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inl rfl) : c.writable (c.frame))⟩

theorem safe (e : Boundary c p s) : Safe c :=
  ⟨initialSafe e,testSafe c,epilogueSafe c,fun nz => ⟨publishPathSafe e nz,backPathSafe e⟩⟩

theorem bound (_e : Boundary c p s) (run : Run c p s t) :
    cost c ≤ 1350 + 11*c.q.table.heads.length := by
  obtain ⟨_,_,_,_,_,_,entry,lookupRun,_⟩ := run
  have a := (lookupEnd entry lookupRun).1
  have st : (stages c).length ≤ 77 := by
    simp only [stages,List.length_append]
    repeat
      first | split | (simp [initial,test,publishPath,backPath,epilogue])
  unfold cost
  omega

end Libp2p.StreamNew.RISCV64
