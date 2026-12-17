import Requirements.OnAcceptedRISCV64Equal
import Proofs.OnAcceptedRISCV64Complete
noncomputable section
namespace Libp2p.OnAccepted.RISCV64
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



theorem startSafePath (c : Call) : Permitted c (startPath c) := by
  intro o ho a n data
  simp only [startPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inl rfl) : c.writable (c.frame))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  · exact .inl ⟨rfl,.inr (.inl rfl)⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))⟩

theorem resumeSafePath (e : Boundary c p s) : Permitted c (resumePath c) := by
  intro o ho a n data
  simp only [resumePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inr (.inl rfl)) : c.writable (c.frame+16))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))⟩
  · exact .inr ⟨rfl,countW e⟩
  · exact .inr ⟨rfl,.inr (.inr ⟨0,by decide,by have := (actionBounds e.valid).1; omega,(BitVec.add_zero _).symm⟩)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inl ⟨16,by decide,by decide,rfl⟩))⟩

theorem smallSafePath (c : Call) : Permitted c (smallPath c) := by
  intro o ho a n data
  simp only [smallPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem refuseSafePath (e : Boundary c p s) (fit : 24 ≤ room c.q) : Permitted c (refusePath c) := by
  intro o ho a n data
  simp only [refusePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,startW e (by omega)⟩
  · exact .inr ⟨rfl,actionW e 8 (by decide) (by omega)⟩
  · exact .inr ⟨rfl,actionW e 16 (by decide) (by omega)⟩
  · exact .inr ⟨rfl,countW e⟩

theorem copySafePath (e : Boundary c p s) (nz : offset c.q ≠ 0) : Permitted c (copyPath c) := by
  intro o ho a n data
  simp only [copyPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inl ⟨24,by decide,by decide,rfl⟩))⟩
  · exact .inr ⟨rfl,rowW e nz 32 (by decide) (by decide)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inl ⟨32,by decide,by decide,rfl⟩))⟩
  · exact .inr ⟨rfl,rowW e nz 40 (by decide) (by decide)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inl ⟨40,by decide,by decide,rfl⟩))⟩
  · exact .inr ⟨rfl,rowW e nz 48 (by decide) (by decide)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inl ⟨48,by decide,by decide,rfl⟩))⟩
  · exact .inr ⟨rfl,rowW e nz 56 (by decide) (by decide)⟩
  · exact .inr ⟨rfl,headerW e nz⟩
  · exact .inr ⟨rfl,headerW e nz⟩

theorem adoptSafePath (e : Boundary c p s) (fit : 32 ≤ room c.q) : Permitted c (adoptPath c) := by
  intro o ho a n data
  simp only [adoptPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inr rfl))⟩
  · exact .inr ⟨rfl,startW e (by omega)⟩
  · exact .inr ⟨rfl,actionW e 8 (by decide) (by omega)⟩
  · exact .inr ⟨rfl,actionW e 16 (by decide) (by omega)⟩
  · exact .inr ⟨rfl,actionW e 24 (by decide) (by omega)⟩
  · exact .inr ⟨rfl,countW e⟩

theorem undoSafePath (c : Call) : Permitted c (undoPath c) := by
  intro o ho a n data
  simp only [undoPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem exitSafePath (c : Call) : Permitted c (exitPath c) := by
  intro o ho a n data
  simp only [exitPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inl rfl) : c.writable (c.frame))⟩
theorem together {xs ys : List Observation} (a : Permitted c xs) (b : Permitted c ys) :
    Permitted c (xs ++ ys) := by
  intro o h
  exact (List.mem_append.mp h).elim (a o) (b o)


theorem safe (e : Boundary c p s) (run : Run c p s t) : Safe c := by
  obtain ⟨x,y,z,v,_,a,_,_,back,_⟩ := run
  refine ⟨startSafePath c,?_,exitSafePath c,ConnNew.RISCV64.safe a,?_⟩
  · unfold postPath
    apply together (resumeSafePath e)
    split
    · apply together (smallSafePath c)
      split
      · simp [Permitted]
      · exact refuseSafePath e (by omega)
    next nz =>
      apply together (copySafePath e nz)
      split
      · exact undoSafePath c
      · exact adoptSafePath e (by omega)
  · intro fail
    rw [Rollback,if_pos fail] at back
    exact ConnFree.RISCV64.safe back.1 back.2

theorem bound (run : Run c p s t) :
    cost c ≤ 4950 + 11*c.q.allocation.table.heads.length := by
  obtain ⟨x,y,z,v,_,a,r,_,back,_⟩ := run
  have lim : ConnNew.RISCV64.cost c.alloc ≤ 3932 + 11*c.q.allocation.table.heads.length :=
    ConnNew.RISCV64.bound a r
  have free : (releaseTrace c).length ≤ 946 := by
    unfold releaseTrace
    split
    next fail =>
      rw [Rollback,if_pos fail] at back
      exact ConnFree.RISCV64.bound back.2
    · decide
  have post : (postPath c).length ≤ 57 := by
    unfold postPath
    repeat' first | split | (simp only [resumePath,smallPath,refusePath,copyPath,adoptPath,undoPath,
      List.length_append,List.length_cons,List.length_nil]; omega)
  unfold cost
  rw [show (startPath c).length = 11 from rfl,show (exitPath c).length = 4 from rfl]
  omega

end Libp2p.OnAccepted.RISCV64
