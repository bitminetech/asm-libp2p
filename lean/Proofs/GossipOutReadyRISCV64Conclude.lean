import Requirements.GossipOutReadyRISCV64Equal
import Proofs.GossipOutReadyRISCV64Frame
import Proofs.GossipOutReadyReference
import Proofs.GSSendExtRISCV64Equal
import Proofs.GSSendSubRISCV64Equal
noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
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




private theorem deliverUnique {x : Entry} (a : Deliver c p x s t) (d : Deliver c p x s u) : t = u := by
  unfold Deliver at a d
  by_cases h : decision x = 0
  · rw [if_pos h] at a d
    exact a.symm.trans d
  rw [if_neg h] at a d
  obtain ⟨_,e,r⟩ := a
  obtain ⟨_,e',r'⟩ := d
  cases segment_unique e e' rfl
  exact GSSendSub.RISCV64.unique r r'

private theorem beginUnique (a : Begin c p s t) (d : Begin c p s u) : t = u := by
  unfold Begin at a d
  by_cases h : advertise c.q = 0
  · rw [if_pos h] at a d
    exact a.symm.trans d
  rw [if_neg h] at a d
  obtain ⟨_,e,r⟩ := a
  obtain ⟨_,e',r'⟩ := d
  cases segment_unique e e' rfl
  exact GSSendExt.RISCV64.unique r r'

theorem loopUnique {a : Word} {xs : List Entry} {v : Machine} (h : Loop c p a xs v t)
    (g : Loop c p a xs v u) : t = u := by
  induction xs generalizing a v with
  | nil => exact segment_unique h g rfl
  | cons x xs ih =>
    rw [Loop] at h g
    obtain ⟨_,_,_,l,send,r,tail⟩ := h
    obtain ⟨_,_,_,l',send',r',tail'⟩ := g
    cases segment_unique l l' rfl
    cases deliverUnique send send'
    cases segment_unique r r' rfl
    exact ih tail tail'

theorem unique (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨_,_,_,l,d,x,r⟩ := h
  obtain ⟨_,_,_,l',d',x',r'⟩ := g
  cases segment_unique l l' rfl
  cases beginUnique d d'
  cases segment_unique x x' rfl
  exact loopUnique r r'

theorem bound (v : Valid c.q) (run : Run c p s t) : (events c).length ≤ 4050 + 7050*c.q.rows.length := by
  have len {xs : List Entry} {a : Word} {t u : Machine} (run : Loop c p a xs t u)
      (members : ∀ x ∈ xs, x ∈ c.q.rows) : (schedule c a xs).length ≤ 5 + 7050*xs.length := by
    induction xs generalizing a t with
    | nil => simp [schedule,epilogue]
    | cons x xs ih =>
      rw [Loop] at run
      obtain ⟨_,_,_,_,body,_,rest⟩ := run
      have tail := ih rest (fun _ h => members _ (List.mem_cons_of_mem _ h))
      by_cases skip : decision x = 0
      · simp only [schedule,invoke,if_pos skip,resumeTrace,List.length_append,
          List.length_cons,List.length_nil]
        omega
      rw [Deliver,if_neg skip] at body
      obtain ⟨_,_,send⟩ := body
      have step := GSSendSub.RISCV64.bound (c:=c.inner x) ((v.slots x (members x (by simp))).2.2.2 skip) send
      simp only [schedule,invoke,if_neg skip,dispatch,resumeTrace,List.length_append,
        List.length_cons,List.length_nil]
      omega
  obtain ⟨_,_,_,_,beginRun,_,body⟩ := run
  have h := len body (fun _ h => h)
  by_cases skip : advertise c.q = 0
  · simp only [events,initial,if_pos skip,enter,List.length_append,List.length_cons,List.length_nil]
    omega
  rw [Begin,if_neg skip] at beginRun
  obtain ⟨_,_,ext⟩ := beginRun
  have step := GSSendExt.RISCV64.bound ext
  simp only [events,initial,if_neg skip,extensionTrace,enter,List.length_append,List.length_cons,List.length_nil]
  omega

theorem initialSafe (c : Call) :
    Permitted c (initial c) := by
  intro o ho a' n data
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.writable,true_and,true_or,or_true]

theorem extensionTraceSafe (c : Call) :
    Permitted c (extensionTrace c) := by
  intro o ho a' n data
  simp only [extensionTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction

theorem enterSafe (c : Call) :
    Permitted c (enter c) := by
  intro o ho a' n data
  simp only [enter,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.writable,true_and,true_or,or_true]

theorem epilogueSafe (c : Call) :
    Permitted c (epilogue c) := by
  intro o ho a' n data
  simp only [epilogue,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.writable,true_and,true_or,or_true]

theorem invokeSafe (c : Call) {x : Entry} {a : Word} (hx : x ∈ c.q.rows) (topic : x.sub.topic = a) :
    Permitted c (invoke c a) := by
  intro o ho a' n data
  simp only [invoke,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.writable,true_and,true_or,or_true]
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (⟨x,hx,.inl (by rw [topic])⟩)))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (⟨x,hx,.inr (by rw [topic])⟩)))))))

theorem dispatchSafe (c : Call) :
    Permitted c (dispatch c) := by
  intro o ho a' n data
  simp only [dispatch,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.writable,true_and,true_or,or_true]

theorem resumeTraceSafe (c : Call) :
    Permitted c (resumeTrace c) := by
  intro o ho a' n data
  simp only [resumeTrace,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.writable,true_and,true_or,or_true]

end Libp2p.GossipOutReady.RISCV64
