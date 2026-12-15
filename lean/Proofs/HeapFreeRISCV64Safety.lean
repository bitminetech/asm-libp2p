import Proofs.HeapFreeRISCV64Finish
import Proofs.HeapFreeRISCV64Unique
noncomputable section
namespace Libp2p.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem footprint (e : Boundary c p s) (mem : t.mem = (result c p s).mem) : Footprint c p s t := by
  intro a out
  have same (xs : List Edit) (ok : ∀ x ∈ xs, Slot c.q x.1) (m : Machine) :
      (applyEdits (storeWord p) c.state m xs).mem[a.toNat]? = m.mem[a.toNat]? := by
    induction xs generalizing m with
    | nil => rfl
    | cons x xs ih =>
      have w : c.writable (c.state+word x.1) := ⟨_,ok _ List.mem_cons_self,rfl⟩
      refine (ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)) (storeWord p m (c.state+word x.1) x.2)).trans ?_
      apply ShellPollSet.RISCV64.patchWord_outside
      intro j hj eq
      exact out _ (wordOwned e w j hj) (eq.trans (e.contiguous _ w j hj).symm)
  rw [mem]
  exact same _ (outcome e.valid).2.2 _

def OK (c : Call) (xs : List Observation) := ∀ o ∈ xs, Allowed c o

theorem app {xs ys : List Observation} : OK c (xs ++ ys) ↔ OK c xs ∧ OK c ys := by
  simp only [OK,List.mem_append]
  exact ⟨fun h => ⟨fun _ a => h _ (.inl a),fun _ a => h _ (.inr a)⟩,fun h _ a => a.elim (h.1 _) (h.2 _)⟩

theorem cons {o : Observation} {xs : List Observation} :
    OK c (o::xs) ↔ Allowed c o ∧ OK c xs := by simp [OK]

theorem nil : OK c [] := by simp [OK]

theorem op (i : Fin 54) : Allowed c (event c.base i) := by simp [Allowed,event]

theorem rwSlot (i : Fin 54) (j : Nat) (h : Slot c.q j) :
    Allowed c (event c.base i (some (c.state+word j,8))) := by
  intro a n eq
  change some (_,8) = some (a,n) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨rfl,Or.inr ⟨_,h,rfl⟩⟩

theorem walkSafe (v : Valid c.q) {r : Chain} (l : Layout c.q r) : OK c (walk c r) := by
  induction r with
  | stop k =>
    have hdr := l.1.2.2.2.2
    have sh := slotHead v l.1
    rw [walk]
    simp only [app,top,cons,op,nil,true_and]
    constructor
    · split
      · exact nil
      rename_i ne
      simp only [probe,cons,op,nil,true_and,and_true]
      exact rwSlot _ _ (slotTag v (l.2.1 ne))
    simp only [attach,app,cons,op,nil,true_and,and_true]
    refine ⟨⟨⟨rwSlot _ _ sh,rwSlot _ _ (slotTag v hdr),
      rwSlot _ _ (slotBlock v hdr 8 (by decide) (by decide)),
      rwSlot _ _ (slotBlock v hdr 16 (by decide) (by decide))⟩,?_⟩,rwSlot _ _ sh⟩
    cases hn : c.q.first k.order with
    | none => exact nil
    | some y =>
      simp only [cons,op,nil,true_and,and_true]
      exact rwSlot _ _ (slotBlock v (inside (l.2.2 _ hn).1) 16 (by decide) (by decide))
  | join k rest ih =>
    have hdr := inside l.2.1.1
    have prev := l.2.1.2.1
    have next := l.2.1.2.2.1
    have pick : OK c (choose c k) := by
      unfold choose
      split <;> simp only [cons,op,nil,and_self]
    have det : OK c (detach c k) := by
      simp only [detach,app,cons,op,nil,true_and,and_true]
      refine ⟨⟨⟨rwSlot _ _ (slotBlock v hdr 8 (by decide) (by decide)),
        rwSlot _ _ (slotBlock v hdr 16 (by decide) (by decide)),rwSlot _ _ (slotTag v hdr)⟩,?_⟩,?_⟩
      · cases hp : c.q.prev k.buddy with
        | none =>
          simp only [cons,nil,and_true]
          exact rwSlot _ _ (slotHead v l.1)
        | some x =>
          rw [hp] at prev
          simp only [cons,nil,op,true_and,and_true]
          exact rwSlot _ _ (slotBlock v (inside prev.1) 8 (by decide) (by decide))
      cases hn : c.q.next k.buddy with
      | none => exact nil
      | some y =>
        rw [hn] at next
        simp only [cons,nil,op,true_and,and_true]
        exact rwSlot _ _ (slotBlock v (inside next.1) 16 (by decide) (by decide))
    rw [walk]
    simp only [app,top,probe,promote,cons,op,nil,true_and,and_true,det,pick,ih l.2.2.2]
    exact rwSlot _ _ (slotTag v hdr)

theorem safe (e : Boundary c p s) : Safe c := by
  have arg : Allowed c (event c.base 0 (some (c.input,8))) := by
    intro a n eq
    change some (c.input,8) = some (a,n) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨rfl,Or.inl rfl⟩
  change OK c (events c)
  simp only [events,app,beginFree,leave,cons,op,nil,arg,true_and,and_true]
  cases eq : c.q.block with
  | none => exact nil
  | some k =>
    have v := e.valid
    simp only [app,prepare,cons,op,nil,true_and,and_true]
    exact ⟨⟨rwSlot _ _ (fixed v (by decide) (by decide)),
      rwSlot _ _ (slotTag v (v.allocated _ eq).1.2.2.2.2),
      rwSlot _ _ (fixed v (by decide) (by decide)),rwSlot _ _ (fixed v (by decide) (by decide)),
      rwSlot _ _ (fixed v (by decide) (by decide))⟩,walkSafe v (v.layout _ eq)⟩

theorem walkBound (c : Call) (r : Chain) : (walk c r).length ≤ 26*r.depth+19 := by
  induction r with
  | stop k =>
    rw [walk]
    split <;> cases hn : c.q.first k.order <;> simp [top,probe,attach,hn,Chain.depth]
  | join k rest ih =>
    have pick : (choose c k).length ≤ 2 := by unfold choose; split <;> simp
    cases hp : c.q.prev k.buddy <;> cases hn : c.q.next k.buddy <;>
      simp [walk,top,probe,detach,promote,hp,hn,Chain.depth] <;> omega

theorem bound (e : Boundary c p s) : (events c).length ≤ 930 := by
  cases eq : c.q.block with
  | none => simp [events,eq,beginFree,leave]
  | some k =>
    have := stepsBound (maximal c.q k) (e.valid.layout _ eq) e.valid
    have := walkBound c (chain c.q k)
    simp [events,eq,beginFree,prepare,leave]
    omega

end Libp2p.HeapFree.RISCV64
