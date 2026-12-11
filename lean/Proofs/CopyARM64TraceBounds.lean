import Requirements.CopyARM64Equal
import Proofs.CopyARM64Rights

namespace Libp2p.Copy.ARM64

open Arm64

theorem validationLength (base descriptor : Word) (job : WordJob) :
    (validationEvents base descriptor job).length ≤ 29 := by
  have routeBound : (routeSites job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count).length ≤ 11 := by
    unfold routeSites
    repeat' split
    all_goals decide +kernel
  have dstBound : (List.take (rangeLen job.destinationOffset job.stateExtent)
      ([3, 4, 5, 6, 7] : List Site)).length ≤ 5 := by
    simpa only [List.length_take] using Nat.min_le_right (rangeLen job.destinationOffset job.stateExtent) 5
  have srcTail (extent : Word) :
      (([22, 23, 24, 25, 26] : List Site).take (rangeLen job.sourceOffset extent) ++
        if checkRange job.sourceOffset job.count extent then [] else [27, 28]).length ≤ 7 := by
    have span : min (rangeLen job.sourceOffset extent) 5 ≤ 5 := Nat.min_le_right _ _
    split
    · simpa only [List.append_nil, List.length_take] using Nat.le_trans span (by decide : 5 ≤ 7)
    · simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
      omega
  simp only [validationEvents, List.length_map, validationSites]
  split
  · simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil]
    omega
  · split
    · simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil]
      omega
    · have rest := srcTail (if job.mode = 0 then job.sourceExtent else job.stateExtent)
      simp only [List.length_append, List.length_cons, List.length_nil] at rest ⊢
      omega

theorem passesLength (wide : Bool) (base : Word) (n : Nat) (src dst : Word) :
    (passesEvents wide base n src dst).length ≤ 6 * n := by
  induction n generalizing src dst with
  | zero => simp [passesEvents]
  | succ n ih =>
    have one : (passEvents wide base src dst).length ≤ 6 := by cases wide <;> simp [passEvents] <;> omega
    have rest := ih (src + BitVec.ofNat 64 (passWidth wide)) (dst + BitVec.ofNat 64 (passWidth wide))
    simp only [passesEvents, List.length_append]
    omega

theorem callLength (base : Word) (s : State) : (callTrace base s).length ≤ 34 + 6 * (readJob s).count.toNat := by
  have head := validationLength base (s.readReg64 .x0) (readJob s)
  cases payload : (callPlan s).2 with
  | none =>
    simp only [callTrace, List.length_append, outcomeEvents, payload, List.nil_append, exitEvents,
      List.length_cons, List.length_nil]
    omega
  | some triple =>
    obtain ⟨src, dst, count⟩ := triple
    have same : count = (readJob s).count := by
      unfold callPlan wordPlan at payload
      repeat' split at payload
      all_goals (first | cases payload; rfl | cases payload)
    have words := passesLength true base (count.toNat / 8) src dst
    have bytes := passesLength false base (count.toNat % 8)
      (src + BitVec.ofNat 64 (8 * (count.toNat / 8))) (dst + BitVec.ofNat 64 (8 * (count.toNat / 8)))
    simp only [callTrace, List.length_append, outcomeEvents, payload, exitEvents, mixedEvents,
      List.length_cons, List.length_nil]
    rw [← same]
    omega

private theorem readOffsets (i : Site) (off : Word)
    (present : jobReadOffset i = some off) : off.toNat ≤ 40 := by
  unfold jobReadOffset at present
  repeat' split at present
  all_goals cases present <;> decide

theorem descriptorAccess {base : Word} {s : State} {ext aux : Nat}
    (e : Entry base s ext aux) {event : Event}
    (mem : event ∈ validationEvents base (s.readReg64 .x0) (readJob s)) {access : DataAccess}
    (accessed : access ∈ event.2) : AccessWithin s ext aux access := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp mem
  obtain ⟨off, item, rfl⟩ := List.mem_map.mp accessed
  have offValue : jobReadOffset site = some off := by
    cases opt : jobReadOffset site with
    | none => simp [opt] at item
    | some v =>
      have eq : off = v := by simpa [opt] using item
      rw [eq]
  have bound := readOffsets site off offValue
  intro i hi
  have descriptor := e.descriptorFit
  have shift : (s.readReg64 .x0 + off).toNat = (s.readReg64 .x0).toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  change (s.readReg64 .x0 + off).toNat + i < 2^64 ∧
    (Within (s.readReg64 .x0).toNat 48 ((s.readReg64 .x0 + off).toNat + i) ∨
      accessSource s ext aux ((s.readReg64 .x0 + off).toNat + i))
  change i < 8 at hi
  rw [shift]
  exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩

def PayloadAccess (src dst : Word) (length : Nat) (access : DataAccess) : Prop :=
  ∀ i < access.count, Within (if access.write then dst.toNat else src.toNat) length (access.address.toNat + i)

theorem passAccess (wide : Bool) (base src dst : Word) (length offset n : Nat)
    (srcFit : src.toNat + length < 2^64) (dstFit : dst.toNat + length < 2^64)
    (apron : offset + passWidth wide * n ≤ length) :
    ∀ event ∈ passesEvents wide base n (src + BitVec.ofNat 64 offset) (dst + BitVec.ofNat 64 offset),
      ∀ access ∈ event.2, PayloadAccess src dst length access := by
  induction n generalizing offset with
  | zero => simp [passesEvents]
  | succ n ih =>
    intro event hit access member
    rw [passesEvents, List.mem_append] at hit
    have split : offset + passWidth wide + passWidth wide * n ≤ length := by
      rw [Nat.mul_succ] at apron
      omega
    rcases hit with present | later
    · have fits (address : Word) (space : address.toNat + length < 2^64) :
          (address + BitVec.ofNat 64 offset).toNat = address.toNat + offset := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have source : PayloadAccess src dst length ⟨src + BitVec.ofNat 64 offset, passWidth wide, false⟩ := by
        intro i hi
        change i < passWidth wide at hi
        change Within src.toNat length ((src + BitVec.ofNat 64 offset).toNat + i)
        rw [fits src srcFit]
        exact ⟨by omega, by omega⟩
      have destination : PayloadAccess src dst length ⟨dst + BitVec.ofNat 64 offset, passWidth wide, true⟩ := by
        intro i hi
        change i < passWidth wide at hi
        change Within dst.toNat length ((dst + BitVec.ofNat 64 offset).toNat + i)
        rw [fits dst dstFit]
        exact ⟨by omega, by omega⟩
      cases wide <;> simp only [passEvents, Bool.false_eq_true, if_false, if_true,
        List.mem_cons, List.not_mem_nil, or_false] at present
      · rcases present with rfl | rfl | rfl | rfl | rfl
        all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        all_goals (first | exact member.elim | subst access; exact source | subst access; exact destination)
      · rcases present with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        all_goals (first | exact member.elim | subst access; exact source | subst access; exact destination)
    · simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at later
      exact ih _ split event later access member

theorem mixedAccess {base src dst : Word} {length : Nat}
    (srcFit : src.toNat + length < 2^64) (dstFit : dst.toNat + length < 2^64)
    {event : Event} (seen : event ∈ mixedEvents base src dst length)
    {access : DataAccess} (touched : access ∈ event.2) : PayloadAccess src dst length access := by
  have ws : 0 + passWidth true * (length / 8) ≤ length := by simp [passWidth]; omega
  have bs : 8 * (length / 8) + passWidth false * (length % 8) ≤ length := by
    simp [passWidth]
    omega
  have head := passAccess true base src dst length 0 (length / 8) srcFit dstFit ws
  have tail := passAccess false base src dst length (8 * (length / 8)) (length % 8) srcFit dstFit bs
  simp only [mixedEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with ((first | second | third) | bytes) | last
  · exact head event (by simpa only [BitVec.add_zero] using first) access touched
  · subst event
    cases touched
  · subst event
    cases touched
  · exact tail event bytes access touched
  · subst event
    cases touched

theorem callAccess {base : Word} {s : State} {ext aux : Nat}
    (e : Entry base s ext aux) {event : Event} (seen : event ∈ callTrace base s)
    {access : DataAccess} (touched : access ∈ event.2) : AccessWithin s ext aux access := by
  rw [callTrace, List.mem_append] at seen
  rcases seen with header | tail
  · exact descriptorAccess e header touched
  · cases payload : (callPlan s).2 with
    | none =>
      simp only [outcomeEvents, payload, List.nil_append, exitEvents, List.mem_cons,
        List.not_mem_nil, or_false] at tail
      rcases tail with rfl | rfl <;> cases touched
    | some triple =>
      obtain ⟨src, dst, count⟩ := triple
      simp only [outcomeEvents, payload, List.mem_append, exitEvents, List.mem_cons,
        List.not_mem_nil, or_false] at tail
      rcases tail with copied | rfl | rfl
      · obtain ⟨r, planned, sr, dest, n⟩ := plan_ranges e.layout payload
        have fit := resolved_fit e.layout planned
        rw [sr, dest, n] at fit
        have own := mixedAccess fit.1 fit.2 copied touched
        obtain ⟨_, dstRange, srcRange⟩ := resolved_bounds _ _ _ _ e.layout planned
        have extMatch : (readJob s).toJob.sourceExtent = ext := e.sourceMatch
        have auxMatch : (readJob s).toJob.stateExtent = aux := e.stateMatch
        rw [dest, n, auxMatch] at dstRange
        rw [sr, n, extMatch, auxMatch] at srcRange
        intro i hi
        have loc := own i hi
        cases w : access.write
        · simp only [w, Bool.false_eq_true, if_false] at loc ⊢
          let k := access.address.toNat + i - src.toNat
          have index : k < count.toNat := by
            unfold Within at loc
            dsimp [k]
            omega
          have add : src.toNat + k = access.address.toNat + i := by
            unfold Within at loc
            dsimp [k]
            omega
          have accessible := srcRange k index
          rw [add] at accessible
          refine ⟨by unfold Within at loc; omega, Or.inr ?_⟩
          have zero : (readJob s).toJob.mode = 0 ↔ (readJob s).mode = 0 := by
            rw [← BitVec.toNat_inj]
            rfl
          simpa only [accessSource, zero] using accessible
        · simp only [w, if_true] at loc ⊢
          let k := access.address.toNat + i - dst.toNat
          have index : k < count.toNat := by
            unfold Within at loc
            dsimp [k]
            omega
          have add : dst.toNat + k = access.address.toNat + i := by
            unfold Within at loc
            dsimp [k]
            omega
          have accessible := dstRange k index
          rw [add] at accessible
          exact ⟨by unfold Within at loc; omega, accessible⟩
      · cases touched
      · cases touched

end Libp2p.Copy.ARM64
