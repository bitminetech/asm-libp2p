import Requirements.AddFromListRISCV64Equal
import Proofs.AddFromListRISCV64Frame
import Proofs.AddFromListReference
noncomputable section
namespace Libp2p.AddFromList.RISCV64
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


private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => simp at len
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' (Nat.succ.inj len)




theorem loopUnique {a : Word} {xs : List Entry} {v : Machine} (h : Loop c p a xs v t)
    (g : Loop c p a xs v u) : t = u := by
  induction xs generalizing a v with
  | nil => exact segment_unique h g rfl
  | cons x xs ih =>
    rw [Loop] at h g
    obtain ⟨y,z,w,l,m,r,tail⟩ := h
    obtain ⟨y',z',w',l',m',r',tail'⟩ := g
    cases segment_unique l l' rfl
    cases MeshAdd.RISCV64.unique m m'
    cases segment_unique r r' rfl
    exact ih tail tail'

theorem unique (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,l',r'⟩ := g
  cases segment_unique l l' rfl
  exact loopUnique r r'

theorem bound (v : Valid c.q) (run : Run c p s t) : (events c).length ≤ 10 + 7053*c.q.rows.length := by
  have len {xs : List Entry} {a : Word} {t u : Machine} (run : Loop c p a xs t u)
      (members : ∀ x ∈ xs, x ∈ c.q.rows) : (schedule c a xs).length ≤ 5 + 7053*xs.length := by
    induction xs generalizing a t with
    | nil => simp [schedule,epilogue]
    | cons x xs ih =>
      rw [Loop] at run
      obtain ⟨_,_,_,_,body,_,rest⟩ := run
      have step := MeshAdd.RISCV64.bound (c:=c.inner x) (v.slots x (members x (by simp))).2.2.2.2 body
      have tail := ih rest (fun _ h => members _ (List.mem_cons_of_mem _ h))
      simp only [schedule,invoke,resumeTrace,List.length_append,List.length_cons,List.length_nil]
      omega
  obtain ⟨_,_,body⟩ := run
  have h := len body (fun _ h => h)
  simp only [events,initial,List.length_append,List.length_cons,List.length_nil]
  omega

theorem initialSafe (c : Call)  :
    Permitted c (initial c) := by
  intro o ho a n data
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data

  all_goals simp only [Call.allowed,Call.readable,Call.writable, true_and,true_or,or_true]

theorem epilogueSafe (c : Call)  :
    Permitted c (epilogue c) := by
  intro o ho a n data
  simp only [epilogue,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data

  all_goals simp only [Call.allowed,Call.readable,Call.writable, true_and,true_or,or_true]

theorem invokeSafe (c : Call) {ptr : Word} (span : ∀ i < 4, c.listMem.Contains (address ptr i)) :
    Permitted c (invoke c ptr) := by
  intro o ho a n data
  simp only [invoke,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals try exact Or.inl (Or.inr ⟨rfl,span⟩)
  all_goals simp only [Call.allowed,Call.readable,Call.writable, true_and,true_or,or_true]

theorem resumeTraceSafe (c : Call)  :
    Permitted c (resumeTrace c) := by
  intro o ho a n data
  simp only [resumeTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data

  all_goals simp only [Call.allowed,Call.readable,Call.writable, true_and,true_or,or_true]

end Libp2p.AddFromList.RISCV64
