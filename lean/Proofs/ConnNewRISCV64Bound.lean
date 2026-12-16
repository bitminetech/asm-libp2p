import Proofs.ConnNewRISCV64Conclude
noncomputable section
namespace Libp2p.ConnNew.RISCV64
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
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inl rfl) : c.writable (c.frame))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  · exact .inr ⟨rfl,stateW (i:=1296) (HeapAlloc.fixedSlot e.valid.heap rfl (by decide))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))⟩
  · exact .inr ⟨rfl,stateW (i:=1304) (HeapAlloc.fixedSlot e.valid.heap rfl (by decide))⟩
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

theorem flagsSafe (c : Call) : Permitted c (flags c) := by
  intro o ho a n data
  simp only [flags,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩

theorem heapPathSafe (c : Call) : Permitted c (heapPath c) := by
  intro o ho a n data
  simp only [heapPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) : c.writable (c.frame+64))⟩

theorem receiveSafe (c : Call) : Permitted c (receive c) := by
  intro o ho a n data
  simp only [receive,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  · exact .inr ⟨rfl,outputW c⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))) : c.writable (c.frame+72))⟩

theorem releaseSafe (e : Boundary c p s) (nz : slot c.q ≠ 0) : Permitted c (release c) := by
  intro o ho a n data
  simp only [release,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,headerW e nz⟩
  · exact .inr ⟨rfl,headerW e nz⟩
  · exact .inr ⟨rfl,outputW c⟩

theorem installSafe (e : Boundary c p s) (nz : slot c.q ≠ 0) : Permitted c (install c) := by
  intro o ho a n data
  simp only [install,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,rowW e nz 128 rfl (by decide)⟩

theorem publishPathSafe (e : Boundary c p s) (nz : slot c.q ≠ 0) : Permitted c (publishPath c) := by
  intro o ho a n data
  simp only [publishPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩
  · exact .inr ⟨rfl,rowW e nz 8 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 16 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 1520 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 1464 rfl (by decide)⟩
  · exact .inr ⟨rfl,rowW e nz 1544 rfl (by decide)⟩
  · exact .inl ⟨rfl,.inr (.inr rfl)⟩
  · exact .inr ⟨rfl,stateW (i:=704) (HeapAlloc.fixedSlot e.valid.heap rfl (by decide))⟩
  · exact .inr ⟨rfl,rowW e nz 64 rfl (by decide)⟩
  · exact .inr ⟨rfl,stateW (i:=1584) (HeapAlloc.fixedSlot e.valid.heap rfl (by decide))⟩
  · exact .inr ⟨rfl,stateW (i:=1584) (HeapAlloc.fixedSlot e.valid.heap rfl (by decide))⟩

theorem epilogueSafe (c : Call) : Permitted c (epilogue c) := by
  intro o ho a n data
  simp only [epilogue,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inl rfl) : c.writable (c.frame))⟩


theorem together {xs ys : List Observation} (a : Permitted c xs) (b : Permitted c ys) :
    Permitted c (xs ++ ys) := by
  intro o h
  exact (List.mem_append.mp h).elim (a o) (b o)

theorem safe (e : Boundary c p s) : Safe c := by
  refine ⟨initialSafe e,?_,epilogueSafe c,?_,?_⟩
  · unfold selectPath
    split
    · exact testSafe c
    · exact together (testSafe c) (flagsSafe c)
  · intro h
    refine ⟨heapPathSafe c,?_,HeapAlloc.RISCV64.safe e.valid.heap⟩
    apply together (receiveSafe c)
    split
    · exact releaseSafe e h.1
    · exact installSafe e h.1
  · intro h
    apply publishPathSafe e
    exact fun g => h (by unfold offset; split <;> first | rfl | exact g)

theorem bound (e : Boundary c p s) (run : Run c p s t) :
    cost c ≤ 3932 + 11*c.q.table.heads.length := by
  obtain ⟨_,_,_,_,_,_,entry,lookupRun,_⟩ := run
  have a := (lookupEnd entry lookupRun).1
  have h : (HeapAlloc.RISCV64.events c.alloc).length ≤ 2600 := HeapAlloc.RISCV64.bound e.valid.heap
  have st : (stages c).length ≤ 62 := by
    simp only [stages,selectPath,receivePath,List.length_append]
    repeat
      first | split | (simp [initial,test,flags,receive,release,install,heapPath,publishPath,epilogue])
  unfold cost
  split <;> omega

end Libp2p.ConnNew.RISCV64
