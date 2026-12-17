import Requirements.StreamKillRISCV64Equal
import Proofs.StreamKillRISCV64Restore
noncomputable section
namespace Libp2p.StreamKill.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2100000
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




theorem unique (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨x,y,z,a,b,d,f⟩ := h
  obtain ⟨x',y',z',a',b',d',f'⟩ := g
  cases segment_unique a a' rfl
  cases segment_unique b b' rfl
  cases StreamFree.RISCV64.unique d d'
  exact segment_unique f f' rfl

theorem bound (run : Run c p s t) : cost c ≤ 2050 + 942*c.q.reset.nodes.length := by
  obtain ⟨_,_,_,_,_,sub,_⟩ := run
  have len : StreamFree.RISCV64.cost c.inner ≤ 2000 + 942*c.q.reset.nodes.length :=
    StreamFree.RISCV64.bound sub
  have short : (suffixPath c).length ≤ 26 := by
    unfold suffixPath
    repeat' first | split | exact Nat.le_of_ble_eq_true rfl
  simp only [cost,show (initial c).length = 14 from rfl,show (epilogue c).length = 3 from rfl]
  omega

theorem initialSafe (c : Call) : Permitted c (initial c) := by
  intro o ho a n data
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem epilogueSafe (c : Call) : Permitted c (epilogue c) := by
  intro o ho a n data
  simp only [epilogue,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem pathHiddenSafe (c : Call) : Permitted c (pathHidden c) := by
  intro o ho a n data
  simp only [pathHidden,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem pathClosedSafe (c : Call) : Permitted c (pathClosed c) := by
  intro o ho a n data
  simp only [pathClosed,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem pathShortSafe (c : Call) : Permitted c (pathShort c) := by
  intro o ho a n data
  simp only [pathShort,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem pathResetSafe (c : Call) (h : ¬room c.q < 24) : Permitted c (pathReset c) := by
  intro o ho a n data
  simp only [pathReset,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true,h,not_false_eq_true]

theorem pathOtherSafe (c : Call) : Permitted c (pathOther c) := by
  intro o ho a n data
  simp only [pathOther,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem pathRemoteSafe (c : Call) : Permitted c (pathRemote c) := by
  intro o ho a n data
  simp only [pathRemote,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem pathProtocolSafe (c : Call) : Permitted c (pathProtocol c) := by
  intro o ho a n data
  simp only [pathProtocol,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem pathFullSafe (c : Call) : Permitted c (pathFull c) := by
  intro o ho a n data
  simp only [pathFull,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true]

theorem pathFailedSafe (c : Call) (h : ¬room c.q < 24) (k : ¬room c.q < 32) : Permitted c (pathFailed c) := by
  intro o ho a n data
  simp only [pathFailed,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.field,Call.writable,true_and,true_or,or_true,h,not_false_eq_true,k]

theorem suffixSafe (c : Call) : Permitted c (suffixPath c) := by
  unfold suffixPath
  split
  · split
    · exact pathHiddenSafe _
    split
    · exact pathClosedSafe _
    split
    · exact pathShortSafe _
    · exact pathResetSafe _ (by assumption)
  split
  · exact pathOtherSafe _
  split
  · exact pathRemoteSafe _
  split
  · exact pathProtocolSafe _
  split
  · exact pathFullSafe _
  next h => exact pathFailedSafe _ (fun w => h (Nat.lt_trans (show (room c.q).toNat < 24 from w)
    (show 24 < 32 by decide))) h

end Libp2p.StreamKill.RISCV64
