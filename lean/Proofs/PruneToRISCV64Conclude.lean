import Requirements.PruneToRISCV64Equal
import Proofs.GSSendPruneRISCV64Equal
import Proofs.PruneToRISCV64Conversion
import Proofs.PruneToReference
noncomputable section
namespace Libp2p.PruneTo.RISCV64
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



theorem unique {c : Call} {p : Mapping} {s t u : Machine}
    (h : Run c p s t) (g : Run c p s u) : t = u := by
  obtain ⟨a,b,x,y,l,v,w,m,r⟩ := h
  obtain ⟨a',b',x',y',l',v',w',m',r'⟩ := g
  cases segment_unique l l' rfl
  cases (BackoffSecs.RISCV64.PruneCall.deterministic v v').1
  cases segment_unique w w' rfl
  cases GSSendPrune.RISCV64.unique m m'
  exact segment_unique r r' rfl

theorem pruneEq (d : GSSendPrune.RISCV64.Call) (p : Mapping) (eq : s.mem = t.mem) :
    (GSSendPrune.RISCV64.result d p s).mem = (GSSendPrune.RISCV64.result d p t).mem := by
  have pre : (GSSendPrune.RISCV64.saved d p s).mem = (GSSendPrune.RISCV64.saved d p t).mem := by
    unfold GSSendPrune.RISCV64.saved GSSendPrune.prepare GSSendPrune.RISCV64.spills
    repeat apply GSSendPrune.RISCV64.storeEq
    exact eq
  have reserve := GSSendPrune.RISCV64.rpcEq p d.reserve pre
  unfold GSSendPrune.RISCV64.result GSSendPrune.reference
  split
  · exact reserve
  apply GSSendPrune.RISCV64.pushEq
  unfold GSSendPrune.fill
  apply GSSendPrune.RISCV64.storeEq
  exact GSSendPrune.RISCV64.emitEq _ _ _ reserve

theorem safe (c : Call) (cal : GSSendPrune.RISCV64.Safe c.prune) : Safe c := by
  refine ⟨?_,cal⟩
  intro o ho a n data
  simp only [localTrace,initial,calculate,update,middle,epilogue,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,or_assoc] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.writable,Call.fields,
    true_and, true_or, or_true]

theorem bound (v : Valid c.q) (run : Run c p s t) : (events c).length ≤ 7061 := by
  obtain ⟨_,_,_,_,_,_,_,mid,_⟩ := run
  have h := GSSendPrune.RISCV64.bound v.prune mid
  have len : (conversion c).length = 18 := rfl
  simp only [events,len,List.length_append,initial,calculate,update,middle,epilogue,List.length_cons,
    List.length_nil]
  omega

end Libp2p.PruneTo.RISCV64
