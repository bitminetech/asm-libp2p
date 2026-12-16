import Proofs.SeenExpireRISCV64Called
import Requirements.SeenExpireRISCV64Equal
noncomputable section
namespace Libp2p.SeenExpire.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



def SafeTrace (c : Call) (es : List Observation) :=
  ∀ o ∈ es, ∀ a n, o.data = some (a,n) → c.allowed a n

theorem SafeTrace.join {es fs : List Observation} (h : SafeTrace c es) (g : SafeTrace c fs) :
    SafeTrace c (es ++ fs) := by
  intro o ho
  exact (List.mem_append.mp ho).elim (h o) (g o)

theorem timeRoom {x : Row} {xs : List Row} (v : SeenDropTail.Valid (dropRequest c.q.cfg x xs)) :
    c.readable (timestamp c.table x) 8 := by
  refine ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr ⟨x.del.target.index*96+40,timestamp_fits v,?_,?_⟩)))))⟩
  · omega
  · unfold timestamp word
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    rfl

theorem safe_initial (c : Call) : SafeTrace c (initial c) := by
  intro o ho a n data
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [event] at data
  all_goals
    obtain ⟨rfl,rfl⟩ := data
    left
    simp [Call.readable,Call.writable]

theorem safe_inspectCount (c : Call) : SafeTrace c (inspectCount c) := by
  intro o ho a n data
  simp only [inspectCount,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [event] at data
  all_goals
    obtain ⟨rfl,rfl⟩ := data
    left
    simp [Call.readable,Call.writable]

theorem safe_inspectTime (c : Call) {x : Row} {xs : List Row} (v : SeenDropTail.Valid (dropRequest c.q.cfg x xs)) : SafeTrace c (inspectTime c x) := by
  intro o ho a n data
  simp only [inspectTime,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [event] at data
  all_goals
    obtain ⟨rfl,rfl⟩ := data
    left
    first | exact timeRoom v |     simp [Call.readable,Call.writable]

theorem safe_invoke (c : Call) : SafeTrace c (invoke c) := by
  intro o ho a n data
  simp only [invoke,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl <;> simp [event] at data
  all_goals
    obtain ⟨rfl,rfl⟩ := data
    left
    simp [Call.readable,Call.writable]

theorem safe_epilogue (c : Call) : SafeTrace c (epilogue c) := by
  intro o ho a n data
  simp only [epilogue,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> simp [event] at data
  all_goals
    obtain ⟨rfl,rfl⟩ := data
    left
    simp [Call.readable,Call.writable]

theorem safe_back (c : Call) : SafeTrace c ([event c.base 28]) := by
  intro o ho a n data
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl <;> simp [event] at data


theorem safeDrop {x : Row} {xs : List Row} (v : SeenDropTail.Valid (dropRequest c.q.cfg x xs))
    (e : SeenDropTail.RISCV64.Boundary (c.inner x xs) p t) :
    SafeTrace c (SeenDropTail.RISCV64.events (c.inner x xs)) := by
  intro o ho a n data
  rcases SeenDropTail.RISCV64.safe e o ho a n data with cnt|other
  · exact .inl ⟨cnt.2,.inr (.inl cnt.1)⟩
  · exact .inr ⟨x,xs,v,other⟩

def Budget (c : Call) (xs : List Row) : Prop :=
  SafeTrace c (schedule c xs) ∧
  (schedule c xs).length ≤ 10 + (32+1000*(2*c.q.cfg.capacity))*xs.length

theorem baseBudget (c : Call) : Budget c [] := by
  refine ⟨by rw [schedule]; exact (safe_inspectCount c).join (safe_epilogue c),?_⟩
  simp [schedule,inspectCount,epilogue]

theorem freshBudget {x : Row} {xs : List Row} (v : SeenDropTail.Valid (dropRequest c.q.cfg x xs))
    (fresh : ¬expired c.q.cfg x = true) : Budget c (x::xs) := by
  unfold Budget
  rw [schedule,if_neg fresh]
  refine ⟨((safe_inspectCount c).join (safe_inspectTime c v)).join (safe_epilogue c),?_⟩
  simp only [inspectCount,inspectTime,epilogue,List.length_append,List.length_cons,List.length_nil,Nat.mul_succ]
  omega

theorem nextBudget {x : Row} {xs : List Row} (v : SeenDropTail.Valid (dropRequest c.q.cfg x xs))
    (e : SeenDropTail.RISCV64.Boundary (c.inner x xs) p t)
    (test : expired c.q.cfg x = true) (tail : Budget c xs) : Budget c (x::xs) := by
  unfold Budget
  rw [schedule,if_pos test]
  refine ⟨((safe_inspectCount c).join (safe_inspectTime c v)).join
    ((((safe_invoke c).join (safeDrop v e)).join (safe_back c)).join tail.1),?_⟩
  have slots : (c.inner x xs).q.del.slots = 2*c.q.cfg.capacity := v.slots
  have bound := SeenDropTail.RISCV64.bound e
  rw [slots] at bound
  have rem := tail.2
  simp only [inspectCount,inspectTime,invoke,List.length_append,List.length_cons,List.length_nil,Nat.mul_succ]
  omega

end Libp2p.SeenExpire.RISCV64
