import Requirements.ScoreDuplicateRISCV64Equal
import Proofs.ScoreDuplicateRISCV64Byte
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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


theorem beginSafe (_e : Boundary c p s)  : Permitted c (beginPath c) := by
  intro o ho a n data
  simp only [beginPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr (.inl ⟨rfl,ok0 c⟩)
  · exact .inr (.inl ⟨rfl,ok16 c⟩)
  · exact .inr (.inl ⟨rfl,ok24 c⟩)
  · exact .inl ⟨rfl,.inr (.inl ⟨24,by decide,rfl⟩)⟩

theorem readSafe (e : Boundary c p s)  : Permitted c (readPath c) := by
  intro o ho a n data
  simp only [readPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · refine .inl ⟨rfl,.inr (.inr ⟨c.q.seen+48,by have := e.valid.seenExtent; omega,?_⟩)⟩
    simp only [seenAddr,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  · exact .inl ⟨rfl,.inr (.inl ⟨0,by decide,(BitVec.add_zero _).symm⟩)⟩
  · refine .inl ⟨rfl,.inr (.inr ⟨c.q.seen+64,by have := e.valid.seenExtent; omega,?_⟩)⟩
    simp only [seenAddr,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl

theorem checkSafe (_e : Boundary c p s)  : Permitted c (checkPath c) := by
  intro o ho a n data
  simp only [checkPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem statusSafe (_e : Boundary c p s)  : Permitted c (statusPath c) := by
  intro o ho a n data
  simp only [statusPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem windowSafe (e : Boundary c p s)  : Permitted c (windowPath c) := by
  intro o ho a n data
  simp only [windowPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inr ⟨1344,by have := e.valid.header; omega,rfl⟩)⟩
  · have h := TopicAt.recordFits e.valid.table e.valid.topic
    unfold TopicAt.slotOffset TopicAt.topicStride at h
    refine .inl ⟨rfl,.inr (.inr ⟨c.q.start + c.q.topic*456+416,by omega,?_⟩)⟩
    rw [topicLocation]; simp only [word,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  · exact .inl ⟨rfl,.inr (.inl ⟨32,by decide,rfl⟩)⟩
  · refine .inl ⟨rfl,.inr (.inr ⟨c.q.seen+56,by have := e.valid.seenExtent; omega,?_⟩)⟩
    simp only [seenAddr,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl

theorem prepareSafe (_e : Boundary c p s)  : Permitted c (preparePath c) := by
  intro o ho a n data
  simp only [preparePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr (.inl ⟨rfl,ok40 c⟩)
  · exact .inr (.inl ⟨rfl,ok48 c⟩)
  · exact .inr (.inl ⟨rfl,ok56 c⟩)

theorem deliverSafe (_e : Boundary c p s)  : Permitted c (deliverPath c) := by
  intro o ho a n data
  simp only [deliverPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem resumeSafe (_e : Boundary c p s)  : Permitted c (resumePath c) := by
  intro o ho a n data
  simp only [resumePath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem penaltySafe (_e : Boundary c p s)  : Permitted c (penaltyPath c) := by
  intro o ho a n data
  simp only [penaltyPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr (.inl ⟨rfl,ok40 c⟩)
  · exact .inr (.inl ⟨rfl,ok48 c⟩)
  · exact .inr (.inl ⟨rfl,ok56 c⟩)

theorem invalidSafe (_e : Boundary c p s)  : Permitted c (invalidPath c) := by
  intro o ho a n data
  simp only [invalidPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem skipSafe (_e : Boundary c p s)  : Permitted c (skipPath c) := by
  intro o ho a n data
  simp only [skipPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem pendingSafe (_e : Boundary c p s)  : Permitted c (pendingPath c) := by
  intro o ho a n data
  simp only [pendingPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inl ⟨16,by decide,rfl⟩)⟩

theorem capacitySafe (_e : Boundary c p s)  : Permitted c (capacityPath c) := by
  intro o ho a n data
  simp only [capacityPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inr (.inl ⟨8,by decide,rfl⟩)⟩

theorem appendSafe (e : Boundary c p s) (free : c.q.entries.length < 12) : Permitted c (appendPath c) := by
  intro o ho a n data
  simp only [appendPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inr (.inr ⟨rfl,free,.inl rfl⟩)
  · exact .inr (.inr ⟨rfl,free,.inr rfl⟩)
  · exact .inr (.inl ⟨rfl,countRegion e⟩)

theorem exitSafe (_e : Boundary c p s)  : Permitted c (exitPath c) := by
  intro o ho a n data
  simp only [exitPath,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact .inl ⟨rfl,.inl (ok0 c)⟩

theorem safe (e : Boundary c p s) : Safe c :=
  ⟨beginSafe e,
    readSafe e,
    checkSafe e,
    statusSafe e,
    windowSafe e,
    prepareSafe e,
    deliverSafe e,
    resumeSafe e,
    penaltySafe e,
    invalidSafe e,
    skipSafe e,
    pendingSafe e,
    capacitySafe e,
    appendSafe e,
    exitSafe e⟩

end Libp2p.ScoreDuplicate.RISCV64
