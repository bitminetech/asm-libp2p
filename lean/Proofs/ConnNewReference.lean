import Requirements.ConnNew
import Proofs.AllocSlotReference
import Proofs.HeapAllocReference

namespace Libp2p.ConnNew
variable {q : Request}

theorem stride (v : Valid q) : AllocSlot.stride q.table = 1680 := by
  rw [AllocSlot.stride,v.layout]

theorem vacancyInside (t : AllocSlot.Request) (xs : List Word) (i : Nat)
    (fit : i+xs.length = t.heads.length) {a w : Word}
    (hit : AllocSlot.vacancy t (AllocSlot.atIndex t i) xs = some (a,w)) :
    AllocSlot.InTable t a := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    rw [AllocSlot.vacancy] at hit
    simp only [List.length_cons] at fit
    split at hit
    · exact ⟨i,by omega,(congrArg Prod.fst (Option.some.inj hit)).symm⟩
    rw [AllocSlot.next] at hit
    exact ih (i+1) (by omega) hit

theorem selected {a w : Word} (hit : selection q = some (a,w)) : AllocSlot.InTable q.table a := by
  apply vacancyInside q.table q.table.heads 0 (by omega) (w:=w)
  rw [AllocSlot.first]
  exact hit

theorem range (v : Valid q) {a : Word} (h : AllocSlot.InTable q.table a) :
    2008 ≤ a.toNat ∧ a.toNat + 1680 ≤ q.heap.start := by
  obtain ⟨i,hi,rfl⟩ := h
  have step := Nat.mul_le_mul_right (AllocSlot.stride q.table) hi
  rw [Nat.succ_mul,stride v] at step
  have bound := v.storage
  unfold AllocSlot.extent at bound
  rw [stride v] at bound
  have start := v.start
  have extent := v.heap.extent
  unfold HeapAlloc.Request.extent at extent
  rw [AllocSlot.atIndex,stride v,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem empty (v : Valid q) : slot q = 0 ↔ selection q = none := by
  unfold slot
  cases h : selection q with
  | none => simp
  | some pair =>
    obtain ⟨a,w⟩ := pair
    have lo := (range v (selected h)).1
    simp only [Option.getD_some,reduceCtorEq,iff_false]
    intro eq
    rw [eq] at lo
    contradiction

theorem inside (h : slot q ≠ 0) : AllocSlot.InTable q.table (slot q) := by
  unfold slot at *
  cases eq : selection q with
  | none => rw [eq] at h; contradiction
  | some pair =>
    obtain ⟨a,w⟩ := pair
    exact selected eq

theorem phase (q : Request) : header q >>> 32 = 1 := by
  unfold header AllocSlot.nextHeader
  rw [BitVec.ushiftRight_or_distrib]
  have zero (w : BitVec 32) : (w.setWidth 64) >>> 32 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_setWidth]
    omega
  rw [zero]
  decide

theorem outcome (v : Valid q) : Outcome q := by
  refine ⟨empty v,fun h => ⟨inside h,phase q⟩,fun _ => HeapAlloc.outcome v.heap,?_,?_⟩
  · rw [← empty v,offset]
    split <;> simp_all
  · unfold offset
    split <;> simp

end Libp2p.ConnNew
