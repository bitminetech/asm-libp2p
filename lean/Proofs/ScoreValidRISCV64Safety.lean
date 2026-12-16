import Proofs.ScoreValidRISCV64Resume
import Requirements.ScoreValidRISCV64Equal
noncomputable section
namespace Libp2p.ScoreValid.RISCV64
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

theorem safe_initial (c : Call) : SafeTrace c (initial c) := by
  intro o ho a n data
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl <;> simp [event] at data
  all_goals
    obtain ⟨rfl,rfl⟩ := data
    left
    simp [Call.readable,Call.writable]

theorem safe_initTrace (c : Call) : SafeTrace c (initTrace c) := by
  intro o ho a n data
  simp only [initTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [event] at data
  all_goals
    obtain ⟨rfl,rfl⟩ := data
    left
    first | assumption | simp [Call.readable,Call.writable]

theorem safe_invoke (c : Call) {b : Word} (ok : c.readable b 2) : SafeTrace c (invoke c b) := by
  intro o ho a n data
  simp only [invoke,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [event] at data
  all_goals
    obtain ⟨rfl,rfl⟩ := data
    left
    first | assumption | simp [Call.readable,Call.writable]

theorem safe_resumeTrace (c : Call) : SafeTrace c (resumeTrace c) := by
  intro o ho a n data
  simp only [resumeTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> simp [event] at data
  all_goals
    obtain ⟨rfl,rfl⟩ := data
    left
    first | assumption | simp [Call.readable,Call.writable]

theorem safe_epilogue (c : Call) : SafeTrace c (epilogue c) := by
  intro o ho a n data
  simp only [epilogue,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp [event] at data
  all_goals
    obtain ⟨rfl,rfl⟩ := data
    left
    first | assumption | simp [Call.readable,Call.writable]


def Certified (c : Call) : List Delivery → List Trace → Prop
  | [], [] => True
  | x::xs, path::other::paths =>
    (∃ p v y, ScoreDelivery.RISCV64.Boundary (c.inner x) p v ∧ ScoreDelivery.RISCV64.Run (c.inner x) p v path other y) ∧
    Certified c xs paths
  | _, _ => False

theorem Certified.same {xs : List Delivery} {es fs : List Trace}
    (h : Certified c xs es) (g : Certified c xs fs) : es = fs := by
  induction xs generalizing es fs with
  | nil => cases es <;> cases fs <;> simp_all [Certified]
  | cons x xs ih =>
    match es,fs with
    | path::other::es, path'::other'::fs =>
      rw [Certified] at h g
      obtain ⟨⟨p,v,y,l,r⟩,he⟩ := h
      obtain ⟨⟨q,v',y',l',r'⟩,hf⟩ := g
      obtain ⟨_,_,_,_,_,_,eq⟩ := ScoreDelivery.RISCV64.publicTrace _ p q v v' l l'
      obtain ⟨a,b,_⟩ := eq _ _ _ _ _ _ r r'
      rw [a,b,ih he hf]
    | [], _ => simp [Certified] at h
    | [_], _ => simp [Certified] at h
    | _, [] => simp [Certified] at g
    | _, [_] => simp [Certified] at g

structure Good (c : Call) (a : Word) (xs : List Delivery) (es : List Trace) : Prop where
  safe : SafeTrace c (schedule c a xs)
  bound : (schedule c a xs).length + es.flatten.length ≤ 5 + 1342*xs.length
  traffic : Traffic c xs es
  valid : Certified c xs es

theorem Good.cons {x : Delivery} {xs : List Delivery} {a : Word} {path other : Trace} {es : List Trace}
    (rest : Good c (a+2) xs es) (ok : c.readable a 2) (member : x ∈ c.q.rows)
    (entry : ScoreDelivery.RISCV64.Boundary (c.inner x) p t)
    (run : ScoreDelivery.RISCV64.Run (c.inner x) p t path other u)
    (len : path.length ≤ 617) (k : other.length ≤ 617)
    (bytes : ScoreDelivery.RISCV64.Traffic (c.inner x) path other) :
    Good c a (x::xs) (path::other::es) := by
  constructor
  · rw [schedule]
    have nested : SafeTrace c (ScoreDelivery.RISCV64.events (c.inner x)) :=
      fun o ho b n d => .inr ⟨x,member,ScoreDelivery.RISCV64.safe _ o ho b n d⟩
    exact (((safe_invoke c ok).join nested).join (safe_resumeTrace c)).join rest.safe
  · have prior := rest.bound
    have localBound := ScoreDelivery.RISCV64.bound (c.inner x)
    rw [schedule]
    simp only [invoke,resumeTrace,List.length_append,List.length_cons,List.length_nil,List.flatten_cons]
    omega
  · rw [Traffic]
    exact ⟨bytes,rest.traffic⟩
  rw [Certified]
  exact ⟨⟨_,_,_,entry,run⟩,rest.valid⟩

end Libp2p.ScoreValid.RISCV64
