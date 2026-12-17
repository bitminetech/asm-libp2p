import Requirements.McPutRISCV64Equal
import Proofs.McPutRISCV64Complete
noncomputable section
namespace Libp2p.McPut.RISCV64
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
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,(.inl (.inl rfl) : c.writable (c.frame))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inl rfl)) : c.writable (c.frame+8))⟩
  · exact .inr ⟨rfl,(.inl (.inr (.inr (rfl))) : c.writable (c.frame+16))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inl rfl))⟩

theorem dropSafePath (c : Call) : Permitted c (dropPath c) := by
  intro o ho a n data
  simp only [dropPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
theorem indexSafePath (c : Call) : Permitted c (indexPath c) := by
  intro o ho a n data
  simp only [indexPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inr (.inl rfl))⟩
  · exact .inl ⟨rfl,.inl (.inr (.inr (rfl)))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨0,by decide,by decide,by simp [word]⟩)))⟩

theorem reloadSafePath (c : Call) : Permitted c (reloadPath c) := by
  intro o ho a n data
  simp only [reloadPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (.inr (.inl rfl))⟩
  · exact .inl ⟨rfl,.inl (.inr (.inr (rfl)))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨24,by decide,by decide,rfl⟩)))⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨64,by decide,by decide,rfl⟩)))⟩

theorem fillSafePath (c : Call) : Permitted c (fillPath c) := by
  intro o ho a n data
  simp only [fillPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨72,by decide,by decide,rfl⟩)))⟩
  · exact .inr ⟨rfl,rowZero c⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨80,by decide,by decide,rfl⟩)))⟩
  · exact .inr ⟨rfl,rowWord c 8 (by decide) (by unfold stride;omega)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨88,by decide,by decide,rfl⟩)))⟩
  · exact .inr ⟨rfl,rowWord c 16 (by decide) (by unfold stride;omega)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨96,by decide,by decide,rfl⟩)))⟩
  · exact .inr ⟨rfl,rowWord c 24 (by decide) (by unfold stride;omega)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨104,by decide,by decide,rfl⟩)))⟩
  · exact .inr ⟨rfl,rowWord c 32 (by decide) (by unfold stride;omega)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨112,by decide,by decide,rfl⟩)))⟩
  · exact .inr ⟨rfl,rowWord c 40 (by decide) (by unfold stride;omega)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨120,by decide,by decide,rfl⟩)))⟩
  · exact .inr ⟨rfl,rowWord c 48 (by decide) (by unfold stride;omega)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨128,by decide,by decide,rfl⟩)))⟩
  · exact .inr ⟨rfl,rowWord c 56 (by decide) (by unfold stride;omega)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨136,by decide,by decide,rfl⟩)))⟩
  · exact .inr ⟨rfl,rowWord c 64 (by decide) (by unfold stride;omega)⟩
  · exact .inr ⟨rfl,rowWord c 72 (by decide) (by unfold stride;omega)⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inr ⟨56,by decide,by decide,rfl⟩)))⟩

theorem testSafePath (c : Call) : Permitted c (testPath c) := by
  intro o ho a n data
  simp only [testPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr (.inl rfl))⟩

theorem wrapSafePath (c : Call) : Permitted c (wrapPath c) := by
  intro o ho a n data
  simp only [wrapPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
theorem exitSafePath (c : Call) : Permitted c (exitPath c) := by
  intro o ho a n data
  simp only [exitPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr ⟨rfl,headWord c⟩
  · exact .inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  · exact .inr ⟨rfl,countWord c⟩
  · exact .inl ⟨rfl,.inl (.inl rfl)⟩

theorem together {xs ys : List Observation} (a : Permitted c xs) (b : Permitted c ys) :
    Permitted c (xs ++ ys) := by
  intro o h
  exact (List.mem_append.mp h).elim (a o) (b o)



theorem resetSafe (c : Call) (n : Nat) (hn : n ≤ c.q.tx) : Permitted c (resetPath c n) := by
  induction n with
  | zero => exact fun _ h => by cases h
  | succ n ih =>
    rw [show resetPath c (n+1) = resetPath c n ++ loopPath c n by
      simp only [resetPath,List.range_succ,List.flatMap_append,List.flatMap_singleton]]
    refine together (ih (by omega)) ?_
    intro o ho a w data
    simp only [loopPath,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl <;>
      simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
    obtain ⟨rfl,rfl⟩ := data
    exact .inr ⟨rfl,rowWord c (80+8*n) (by omega) (by unfold stride;omega)⟩

theorem dropBoundary (run : Run c p s t) (f : full c.q) :
    ∃ x, McDropTail.RISCV64.Boundary c.drop p x := by
  obtain ⟨_,_,_,_,_,ev,_⟩ := run
  rw [Eviction,if_pos f] at ev
  obtain ⟨x,_,entry,_⟩ := ev
  exact ⟨_,entry⟩

theorem safe (run : Run c p s t) : Safe c := by
  refine ⟨startSafePath c,?_,indexSafePath c,?_,?_,?_⟩
  · unfold dropSetup
    split
    · exact dropSafePath c
    · exact fun _ h => by cases h
  · refine together (together (together (together (together (reloadSafePath c) (fillSafePath c)) (resetSafe c _ (Nat.le_refl _))) (testSafePath c)) ?_) (exitSafePath c)
    split
    · exact wrapSafePath c
    · exact fun _ h => by cases h
  · intro f
    obtain ⟨_,bd⟩ := dropBoundary run f
    exact McDropTail.RISCV64.safe bd
  · obtain ⟨_,_,_,_,_,_,_,bd,_⟩ := run
    obtain ⟨_,_,_,h⟩ := (show IdxAdd.RISCV64.MemoryClaim from IdxAdd.RISCV64.equal.memorySafety)
      _ _ _ _ _ _ _ _ bd
    exact h

theorem bound (e : Boundary c p s) (run : Run c p s t) : cost c ≤ 1680 + 2016*c.q.capacity + 4*c.q.tx := by
  have small : (dropSetup c).length ≤ 2 := by unfold dropSetup; split; exact Nat.le_refl 2; exact Nat.zero_le 2
  have extra : (dropTrace c).length ≤ 960 + 2000*c.q.capacity := by
    unfold dropTrace
    split
    · rename_i f
      obtain ⟨_,bd⟩ := dropBoundary run f
      have h : (McDropTail.RISCV64.events c.drop).length ≤ 960 + 1000*c.q.deletion.slots :=
        McDropTail.RISCV64.bound bd
      have slots : c.q.deletion.slots = 2*c.q.capacity := (e.valid.remove f).1.slots
      omega
    · exact Nat.zero_le _
  obtain ⟨_,_,_,_,_,_,_,bd,_⟩ := run
  obtain ⟨_,_,h,_,_⟩ := (show IdxAdd.RISCV64.TerminationClaim from IdxAdd.RISCV64.equal.termination)
    _ _ _ _ _ _ _ _ bd
  change (probeTrace c).length ≤ 8 * (2*c.q.capacity) + 649 at h
  have iter (n : Nat) : (resetPath c n).length = 3*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show resetPath c (n+1) = resetPath c n ++ loopPath c n by
            simp only [resetPath,List.range_succ,List.flatMap_append,List.flatMap_singleton],
          List.length_append,ih,show (loopPath c n).length = 3 from rfl]
      omega
  have post : (postPath c).length ≤ 40 + 3*c.q.tx := by
    simp only [postPath,List.length_append,iter]
    split <;> simp [reloadPath,fillPath,wrapPath,testPath,exitPath] <;> omega
  change 7 + (dropSetup c).length + (dropTrace c).length + 6 + (probeTrace c).length +
    (postPath c).length ≤ _
  omega

end Libp2p.McPut.RISCV64
