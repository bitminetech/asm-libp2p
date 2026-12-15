import Proofs.GSAllocWords
import Requirements.GSAllocRISCV64Equal
noncomputable section
namespace Libp2p.GSAlloc.RISCV64
open Discv5.RISCV64.LinuxRAM
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
variable {c : Call}

theorem stepSafe (v : Valid c.q) {a x d} (step : Legal c.q a x d) :
    ∀ o ∈ record c x, Allowed c o := by
  have stateSlot {i : Nat} (ok : Slot c.q i) :
      ∃ l, Slot c.q l ∧ c.state+word i = c.state+word l := ⟨i,ok,rfl⟩
  have h1464 : ∃ l, Slot c.q l ∧ c.state+1464#64 = c.state+word l := stateSlot (offSlot v)
  have h1472 : ∃ l, Slot c.q l ∧ c.state+1472#64 = c.state+word l := stateSlot (sizeSlot v)
  have h1976 : ∃ l, Slot c.q l ∧ c.state+1976#64 = c.state+word l := stateSlot (usageSlot v)
  cases step with
  | start | large | grow | ready => simp [record,event,Allowed,Call.allowed,Call.writable,Call.readable,Call.field,h1472,-BitVec.add_right_inj]
  | advance lo le hi _ =>
    have hs := stateSlot (headSlot v (Nat.le_of_lt hi))
    simp [record,event,Allowed,Call.allowed,Call.writable,Call.readable,Call.field,hs,h1472,-BitVec.add_right_inj]
  | exhausted =>
    have hs := stateSlot (headSlot v (Nat.le_refl c.q.top))
    simp [record,event,Allowed,Call.allowed,Call.writable,Call.readable,Call.field,hs,h1472,-BitVec.add_right_inj]
  | @take j k pos lo le hi found =>
    have free := v.free _ (Nat.le_trans lo le) hi _ found
    have hs := stateSlot (headSlot v hi)
    have hn := stateSlot (blockSlots v free.1).2.1
    cases eq : c.q.next pos with
    | none => simp [record,event,Allowed,Call.allowed,Call.writable,Call.readable,Call.field,eq,hs,hn,h1464,-BitVec.add_right_inj]
    | some y =>
      have hp := stateSlot (blockSlots v (free.2.2 _ eq).1).2.2.1
      simp [record,event,Allowed,Call.allowed,Call.writable,Call.readable,Call.field,eq,hs,hn,hp,h1464,-BitVec.add_right_inj]
  | @split j k pos lo le block =>
    have hs := stateSlot (headSlot v (Nat.le_trans (Nat.le_succ _) block.2.1))
    obtain ⟨sa,sb,sc,_⟩ := blockSlots v (upperBlock block (Nat.le_trans lo le))
    rw [←Nat.add_assoc] at sa sb sc
    simp [record,event,Allowed,Call.allowed,Call.writable,Call.readable,Call.field,hs,stateSlot sa,stateSlot sb,stateSlot sc,-BitVec.add_right_inj]
  | init block =>
    obtain ⟨sa,sb,sc,_⟩ := chunkSlots v block
    simp [record,event,Allowed,Call.allowed,Call.writable,Call.readable,Call.field,stateSlot sa,stateSlot sb,stateSlot sc,-BitVec.add_right_inj]

  | finish block =>
    have hs := stateSlot (blockSlots v block).1
    simp [record,event,Allowed,Call.allowed,Call.writable,Call.readable,Call.field,hs,h1976,-BitVec.add_right_inj]

theorem safe (v : Valid c.q) : Safe c := by
  suffices ∀ {a xs}, Path c.q a xs → ∀ o ∈ xs.flatMap (record c), Allowed c o from
    this (plan_path v)
  intro a xs path
  induction path with
  | done => simp
  | cons step _ ih =>
    intro o ho
    rcases List.mem_append.mp ho with h|h
    · exact stepSafe (c:=c) v step _ h
    · exact ih _ h

theorem bound (v : Valid c.q) : (events c).length ≤ 2600 := by
  have one (x : Action) : (record c x).length ≤ 20 := by
    cases x with
    | take k pos => cases e : c.q.next pos <;> simp [record,e]
    | _ => simp [record]
  have all (xs : List Action) : (xs.flatMap (record c)).length ≤ 20*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := one x
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact Nat.le_trans (all _) (Nat.mul_le_mul_left 20 (show (plan c.q).length ≤ 130 from length_bound v (plan_path v)))

end Libp2p.GSAlloc.RISCV64
