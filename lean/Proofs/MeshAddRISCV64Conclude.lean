import Requirements.MeshAddRISCV64Equal
import Proofs.GSSendGraftRISCV64Equal
import Proofs.MeshAddRISCV64Delta
import Proofs.MeshAddReference
noncomputable section
namespace Libp2p.MeshAdd.RISCV64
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
  obtain ⟨a,b,l,m,r⟩ := h
  obtain ⟨a',b',l',m',r'⟩ := g
  cases segment_unique l l' rfl
  cases GSSendGraft.RISCV64.unique m m'
  exact segment_unique r r' rfl

theorem graftEq (d : GSSendGraft.RISCV64.Call) (p : Mapping) (eq : s.mem = t.mem) :
    (GSSendGraft.RISCV64.result d p s).mem = (GSSendGraft.RISCV64.result d p t).mem := by
  have pre : (GSSendGraft.RISCV64.saved d p s).mem = (GSSendGraft.RISCV64.saved d p t).mem := by
    unfold GSSendGraft.RISCV64.saved GSSendGraft.prepare GSSendGraft.RISCV64.spills
    repeat apply GSSendGraft.RISCV64.storeEq
    exact eq
  have reserve := GSSendGraft.RISCV64.rpcEq p d.reserve pre
  unfold GSSendGraft.RISCV64.result GSSendGraft.reference
  split
  · exact reserve
  apply GSSendGraft.RISCV64.pushEq
  unfold GSSendGraft.fill
  apply GSSendGraft.RISCV64.storeEq
  exact GSSendGraft.RISCV64.emitEq _ _ _ reserve

theorem changed (e : Boundary c p s) : Delta p c.graft.full (spills c p s) (joined c p s) := by
  have d := Delta.refl p c.graft.full (spills c p s)
  have h0 : c.changes (cell c.state c.q) := .inl rfl
  have d := Delta.word e d (.inr h0) (e.edits _ h0) (c.q.membership ||| 2)
  have h1 : c.changes (cell c.state c.q+8) := .inr (.inl rfl)
  have d := Delta.word e d (.inr h1) (e.edits _ h1) (c.q.now)
  have h2 : c.changes (topicSlot c.state c.q+288) := .inr (.inr (.inl rfl))
  have d := Delta.word e d (.inr h2) (e.edits _ h2) (c.q.mesh+1)
  have h3 : c.changes (c.input+40) := .inr (.inr (.inr (.inl rfl)))
  have d := Delta.word e d (.inr h3) (e.edits _ h3) (peerOffset c.q)
  have h4 : c.changes (c.input+48) := .inr (.inr (.inr (.inr (rfl))))
  have d := Delta.word e d (.inr h4) (e.edits _ h4) (topicOffset c.q)
  exact d

theorem safe (c : Call) (cal : GSSendGraft.RISCV64.Safe c.graft) : Safe c := by
  refine ⟨?_,cal⟩
  intro o ho a n data
  simp only [localTrace,initial,calculate,update,epilogue,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,or_assoc] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [event, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at data <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := data
  all_goals simp only [Call.allowed,Call.readable,Call.writable,Call.changes,Call.fields,
    true_and, true_or, or_true]

theorem bound (v : Valid c.q) (run : Run c p s t) : (events c).length ≤ 7035 := by
  obtain ⟨_,_,_,mid,_⟩ := run
  have h := GSSendGraft.RISCV64.bound v.graft mid
  simp only [events,List.length_append,initial,calculate,update,epilogue,List.length_cons,
    List.length_nil]
  omega

end Libp2p.MeshAdd.RISCV64
