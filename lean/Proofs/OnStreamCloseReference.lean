import Reference.OnStreamClose
import Proofs.SlotReference

namespace Libp2p.OnStreamClose

theorem in_table_iff {q : Request} (v : Valid q) : inTable q ↔ index q < q.streams.count := by
  have c := v.countLimit
  rw [inTable,BitVec.lt_def,Slot.low32_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem location_eq (q : Request) :
    BitVec.ofNat 64 q.streams.start + Slot.low32 q.handle * 368#64 = BitVec.ofNat 64 (slot q) := by
  have idx : Slot.low32 q.handle = BitVec.ofNat 64 (index q) := by
    rw [index,← Slot.low32_nat, BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [idx,slot,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem location_eq_rev (q : Request) :
    Slot.low32 q.handle * 368#64 + BitVec.ofNat 64 q.streams.start = BitVec.ofNat 64 (slot q) := by
  rw [BitVec.add_comm,location_eq]

theorem slot_bound {q : Request} (v : Valid q) (inside : inTable q) :
    0 < slot q ∧ slot q % 8 = 0 ∧ slot q + 368 ≤ q.extent := by
  have bound := (in_table_iff v).mp inside
  have aligned := v.aligned
  have header := v.startAfterHeader
  have fits : q.streams.start + q.streams.count * 368 ≤ q.extent := v.inState
  unfold slot Stream.stride
  omega

theorem header_fits {q : Request} (v : Valid q) : 2008 ≤ q.extent := by
  have h := v.startAfterHeader
  have f := v.inState
  omega

theorem matches_iff (q : Request) :
    matchesGeneration q ↔ (header q).toNat % 2^32 = q.handle.toNat / 2^32 := by
  rw [matchesGeneration,← BitVec.toNat_inj,Slot.low32_nat,Slot.high32_nat]
  rfl

theorem live_iff (q : Request) : live q ↔ (header q).toNat / 2^32 ≠ 0 := by
  rw [live,ne_eq,← BitVec.toNat_inj,Slot.high32_nat]
  rfl

theorem outcome {q : Request} (v : Valid q) : Outcome q := by
  have pos : slot q ≠ 0 := by
    have h := v.startAfterHeader
    unfold slot
    omega
  have choice : selected q = (if hit q then slot q else 0) := by
    unfold selected AppStream.lookup
    change AppStream.visibleOffset
      (if index q < q.streams.count then
        if (header q).toNat % 2^32 = q.handle.toNat / 2^32 ∧ (header q).toNat / 2^32 ≠ 0
        then slot q else 0 else 0) q.read = _
    simp only [← in_table_iff v,← matches_iff,← live_iff]
    by_cases h : inTable q ∧ matchesGeneration q ∧ live q
    · simp [AppStream.visibleOffset,hit,h.1,h.2.1,h.2.2,pos,app,visible,kind,flags,
        AppStream.kindField,AppStream.applicationKind,AppStream.flagsField]
    · have miss : ¬hit q := fun a => h ⟨a.1,a.2.1,a.2.2.1⟩
      rw [if_neg miss]
      by_cases inside : inTable q
      · rw [if_pos inside,if_neg (fun a => h ⟨inside,a⟩)]
        simp [AppStream.visibleOffset]
      · rw [if_neg inside]
        simp [AppStream.visibleOffset]
  refine ⟨choice,?_⟩
  intro off
  unfold reference
  rw [choice]
  by_cases yes : hit q
  · rw [if_pos yes]
    by_cases same : off = slot q + 24
    · subst off
      exact (if_pos ⟨pos,rfl⟩).trans (if_pos ⟨yes,rfl⟩).symm
    · simp [same]
  · simp [yes]

theorem route_same {α : Type} {q r : Request} (layout : SameLayout q r)
    (a b c d e f g : List α) : route q a b c d e f g = route r a b c d e f g := by
  obtain ⟨_,cnt,key,h,k,flagsEq⟩ := layout
  simp only [route,inTable,matchesGeneration,live,app,visible,cnt,key,h,k,flagsEq]
  rfl

theorem slot_same {q r : Request} (layout : SameLayout q r) : slot q = slot r := by
  simp only [slot,index,layout.1,layout.2.2.1]

theorem testedReport (a : Word) : ((a &&& 128#64) ≠ 0#64) ↔ AppStream.reported a = true := by
  unfold AppStream.reported
  have mask : a &&& 128#64 = if a.getLsbD 7 then 128#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases isBit : i = 7
    · subst i
      cases a.getLsbD 7 <;> decide
    · have no : (128#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (128 : Nat).testBit i = false
        have yes : (128 : Nat) = 2^7 := rfl
        rw [yes, Nat.testBit_two_pow]
        simp [Ne.symm isBit]
      rw [no, Bool.and_false]
      cases a.getLsbD 7
      · simp
      · exact no.symm
  rw [mask]
  cases a.getLsbD 7 <;> decide

theorem route_mem {α : Type} {q : Request} {a b c d e f g : List α} {o : α}
    (member : o ∈ route q a b c d e f g) :
    o ∈ a ∨ o ∈ g ∨ (inTable q ∧ o ∈ b ++ c ++ d ++ e ++ f) := by
  unfold route at member
  repeat' split at member
  all_goals simp only [List.mem_append,List.not_mem_nil] at member ⊢
  all_goals grind

end Libp2p.OnStreamClose
