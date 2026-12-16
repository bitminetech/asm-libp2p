import Requirements.StreamNew
import Proofs.AllocSlotReference
import Proofs.StreamIndexReference

namespace Libp2p.StreamNew
set_option maxRecDepth 8000
variable {q : Request}

theorem stride (v : Valid q) : AllocSlot.stride q.streams = 368 := by
  rw [AllocSlot.stride,v.layout]

theorem available (h : q.count.toNat < 256) : q.table = q.streams := by
  simp [Request.table,h]

theorem mask (v : Valid q) :
    word q.streams.heads.length &&& ((q.count >>> 8) - 1) = word q.table.heads.length := by
  have n := v.count
  by_cases h : q.count.toNat < 256
  · have z : q.count >>> 8 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h]
      rfl
    rw [available h,z]
    exact BitVec.and_allOnes
  · have full : q.count = 256 := by
      apply BitVec.eq_of_toNat_eq
      change q.count.toNat = 256
      omega
    simp [Request.table,full]

theorem full (h : q.count.toNat = 256) : slot q = 0 := by
  simp [slot,selection,Request.table,h,AllocSlot.vacancy]

theorem room (v : Valid q) (has : slot q ≠ 0) : q.count.toNat < 256 := by
  have n := v.count
  exact Nat.lt_of_le_of_ne n (fun h => has (full h))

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

theorem row (v : Valid q) (i : Nat) (hi : i < q.streams.heads.length) :
    (AllocSlot.atIndex q.streams i).toNat = q.streams.offset + i * 368 ∧
      q.streams.offset + i * 368 + 368 ≤ q.extent := by
  have fit := v.table.2.2.2.2
  have cap := v.storage
  have step := Nat.mul_le_mul_right 368 hi
  unfold AllocSlot.extent at fit cap
  rw [stride v] at fit cap
  rw [Nat.succ_mul] at step
  rw [AllocSlot.atIndex,stride v,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

theorem empty (v : Valid q) : slot q = 0 ↔ selection q = none := by
  unfold slot
  cases h : selection q with
  | none => simp
  | some pair =>
    obtain ⟨a,w⟩ := pair
    have sel := selected h
    have hcount : q.count.toNat < 256 := by
      apply Classical.byContradiction
      intro nh
      simp [selection, Request.table, nh, AllocSlot.vacancy] at h
    rw [available hcount] at sel
    obtain ⟨i, hi, rfl⟩ := sel
    simp only [Option.getD_some,reduceCtorEq,iff_false]
    intro eq
    have fit := (row v i hi).1
    rw [eq] at fit
    have lo := v.table.1
    change 0 = _ at fit
    omega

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

theorem record (v : Valid q) (h : slot q ≠ 0) :
    (index q).toNat < q.streams.heads.length ∧
    (slot q).toNat = q.streams.offset + (index q).toNat * 368 := by
  have a := inside h
  rw [available (room v h)] at a
  obtain ⟨i,hi,eq⟩ := a
  have nat : (slot q).toNat = StreamAt.slotOffset q.streams.offset i :=
    (congrArg BitVec.toNat eq).trans (row v i hi).1
  have limit := v.table.2.2.2.1
  unfold AllocSlot.capacity at limit
  rw [index,nat,StreamIndex.slotIndex_slotOffset,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ⟨hi,rfl⟩

theorem streamIndex (v : Valid q) (h : slot q ≠ 0) :
    (((slot q - word q.streams.offset) * 0x1d37a6f4e#64).extractLsb' 5 32).setWidth 64 = index q := by
  have cap := v.table.2.2.2.1
  unfold AllocSlot.capacity at cap
  have off : (word q.streams.offset).toNat = q.streams.offset := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := v.table.2.2.2.2; omega)]
  obtain ⟨hi,eq⟩ := record v h
  have machine := StreamIndex.reciprocal_value (slot q) (word q.streams.offset) (index q).toNat
    (by rw [off]; exact eq) (by omega)
  rw [off] at machine
  exact machine

theorem outcome (v : Valid q) : Outcome q := by
  refine ⟨empty v,full,fun h => ⟨?_,phase q,(record v h).1,?_⟩⟩
  · have a := inside h
    rw [available (room v h)] at a
    exact a
  · have := room v h
    rw [BitVec.toNat_add]
    change (q.count.toNat + 1) % 2^64 ≤ 256
    omega

end Libp2p.StreamNew
