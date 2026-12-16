import Proofs.OnStreamWriteRISCV64Conclude
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

theorem initialSafe (c : Call) : Permitted c (initial c) := by
  intro o ho a n data
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem missingSafe (c : Call) : Permitted c (missing c) := by
  intro o ho a n data
  simp only [missing,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem closedSafe (c : Call) : Permitted c (closed c) := by
  intro o ho a n data
  simp only [closed,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem activeSafe (c : Call) : Permitted c (active c) := by
  intro o ho a n data
  simp only [active,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem queuePathSafe (c : Call) : Permitted c (queuePath c) := by
  intro o ho a n data
  simp only [queuePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem abortPathSafe (c : Call) : Permitted c (abortPath c) := by
  intro o ho a n data
  simp only [abortPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem epilogueSafe (c : Call) : Permitted c (epilogue c) := by
  intro o ho a n data
  simp only [epilogue,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem safe (run : Run c p s t) : Safe c := by
  refine ⟨initialSafe c,?_,epilogueSafe c,?_,?_⟩
  · unfold selectPath
    split
    · exact missingSafe c
    split
    · exact closedSafe c
    · exact activeSafe c
  · intro h
    obtain ⟨_,entry⟩ := queueEntry run h
    refine ⟨queuePathSafe c,?_,StreamQueue.RISCV64.safe entry⟩
    intro o member a n data
    simp only [List.mem_singleton] at member
    subst o
    contradiction
  · exact fun h => ⟨abortPathSafe c,(abortFacts run h).1⟩

theorem lookupBound (c : Call) (p : Mapping) (x : Machine) : (lookupTrace c p x).length ≤ 60 := by
  have leaf : (Slot.RISCV64.path (Stream.RISCV64.leafCall c.lookup.streamCall) p x).length ≤ 22 := by
    unfold Slot.RISCV64.path
    repeat' split
    all_goals decide
  have suffix : (AppStream.RISCV64.suffixPath c.lookup p x).length ≤ 17 := by
    unfold AppStream.RISCV64.suffixPath
    dsimp only
    repeat' split
    all_goals decide
  simp only [lookupTrace,List.length_map,AppStream.RISCV64.trace,List.length_append,
    Stream.RISCV64.trace,Stream.RISCV64.leafTrace,Stream.RISCV64.beforeCall,Stream.RISCV64.afterCall,
    AppStream.RISCV64.prefixPath,List.length_cons,List.length_nil]
  omega

theorem bound (run : Run c p s t) (x : Machine) :
    (events c p x).length ≤ 2800 + 6*c.q.queue.count + 942*c.q.abort.reset.nodes.length := by
  have lookup := lookupBound c p x
  have small : (selectPath c).length ≤ 15 := by
    unfold selectPath
    repeat' first | split | exact Nat.le_of_ble_eq_true rfl
  have limit (a : Active c.q ∧ Fits c.q) :
      (StreamQueue.RISCV64.events c.enqueue).length ≤ 2640 + 6*c.q.queue.count := by
    obtain ⟨_,entry⟩ := queueEntry run a
    exact StreamQueue.RISCV64.bound entry
  simp only [events,List.length_append,show (initial c).length = 8 from rfl,
    show (epilogue c).length = 4 from rfl]
  split
  next h =>
    have := limit h
    simp only [List.length_append,show (queuePath c).length = 5 from rfl,List.length_cons,List.length_nil]
    split
    next r =>
      have := (abortFacts run r).2
      rw [List.length_append,show (abortPath c).length = 6 from rfl]; omega
    next => simp only [List.length_nil]; omega
  next =>
    split
    next r =>
      have := (abortFacts run r).2
      rw [List.length_append,show (abortPath c).length = 6 from rfl]; simp only [List.length_nil]; omega
    next => simp only [List.length_nil]; omega

end Libp2p.OnStreamWrite.RISCV64
