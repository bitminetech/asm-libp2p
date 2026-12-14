import Proofs.QEvDropARM64Control

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span subspan)
open Copy.ARM64 (Event DataAccess)

private theorem allowed_stack {s : State} {records : Events} {accepted offset : Nat}
    (fit : offset + 8 ≤ 80) (write : Bool) :
    accessAllowed s records accepted ⟨slot s offset, 8, write⟩ :=
  fun i => Or.inl (subspan fit ⟨i.val, i.isLt, rfl⟩)

private theorem allowed_count {s : State} {records : Events} {accepted : Nat} (write : Bool) :
    accessAllowed s records accepted ⟨countAddress s, 8, write⟩ := by
  intro i
  have inCount : Span (countAddress s) 8 (countAddress s + BitVec.ofNat 64 i.val) :=
    ⟨i.val, i.isLt, rfl⟩
  cases write
  · exact Or.inr (Or.inr (subspan (offset := 16) (by decide) inCount))
  · exact Or.inr (Or.inl inCount)

private theorem allowed_input {s : State} {records : Events} {accepted : Nat} :
    accessAllowed s records accepted ⟨inputAddress s, 8, false⟩ :=
  fun i => Or.inr (Or.inl ⟨i.val, i.isLt, rfl⟩)

private theorem allowed_setup {base : Addr} {s : State} {records : Events} {accepted : Nat}
    {event : Event} (seen : event ∈ setupTrace base s) {access : DataAccess} (touch : access ∈ event.2) :
    accessAllowed s records accepted access := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp seen
  dsimp only at touch
  split at touch
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at touch
    rcases touch with rfl | rfl
    · exact allowed_stack (by decide) true
    · exact allowed_stack (by decide) true
  · cases List.mem_singleton.mp touch
    exact allowed_input
  · cases List.mem_singleton.mp touch
    exact allowed_count false
  · exact False.elim (List.not_mem_nil touch)

private theorem allowed_prepare {base : Addr} {s : State} {records : Events} {accepted : Nat}
    {event : Event} (seen : event ∈ prepareTrace base s) {access : DataAccess} (touch : access ∈ event.2) :
    accessAllowed s records accepted access := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp seen
  change access ∈ ((match i + 13 with
    | 14 => [⟨countAddress s, 8, true⟩]
    | 18 => [⟨slot s 16, 8, true⟩, ⟨slot s 24, 8, true⟩]
    | 23 => [⟨slot s 32, 8, true⟩, ⟨slot s 40, 8, true⟩]
    | 25 => [⟨slot s 48, 8, true⟩, ⟨slot s 56, 8, true⟩]
    | _ => []) : List DataAccess) at touch
  split at touch
  · cases List.mem_singleton.mp touch
    exact allowed_count true
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at touch
    rcases touch with rfl | rfl
    · exact allowed_stack (by decide) true
    · exact allowed_stack (by decide) true
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at touch
    rcases touch with rfl | rfl
    · exact allowed_stack (by decide) true
    · exact allowed_stack (by decide) true
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at touch
    rcases touch with rfl | rfl
    · exact allowed_stack (by decide) true
    · exact allowed_stack (by decide) true
  · exact False.elim (List.not_mem_nil touch)

private theorem allowed_return {base : Addr} {s : State} {records : Events} {accepted : Nat}
    {event : Event} (seen : event ∈ returnTrace base s) {access : DataAccess} (touch : access ∈ event.2) :
    accessAllowed s records accepted access := by
  simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at touch
    rcases touch with rfl | rfl
    · exact allowed_stack (by decide) false
    · exact allowed_stack (by decide) false
  · exact False.elim (List.not_mem_nil touch)

private theorem allowed_scan (base : Addr) (s : State) (records : Events) (accepted : Nat)
    (rest : Events) (cursor left : Nat)
    (limit : cursor + byteCount rest ≤ capacity)
    (widths : ∀ record ∈ rest, 16 ≤ record.length) :
    ∀ event ∈ scanTrace base (partAddress s) cursor rest left, ∀ access ∈ event.2,
      accessAllowed s records accepted access := by
  induction rest generalizing cursor left with
  | nil => cases left <;> simp [scanTrace]
  | cons record rest ih =>
    cases left with
    | zero => simp [scanTrace]
    | succ left =>
      intro event seen access touch
      rw [scanTrace, List.mem_append] at seen
      rcases seen with first | tail
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp first
        by_cases test : j = 3
        · subst j
          change access ∈ [⟨partAddress s + BitVec.ofNat 64 cursor, 8, false⟩] at touch
          cases List.mem_singleton.mp touch
          intro i
          apply Or.inr
          apply Or.inr
          refine ⟨24 + cursor + i.val, ?_, ?_⟩
          · have length := widths record (by simp)
            simp only [byteCount] at limit
            unfold partOffset
            have hi : i.val < 8 := i.isLt
            omega
          · simp [partAddress, BitVec.ofNat_add, BitVec.add_assoc]
        · simp [test] at touch
      · exact ih (cursor + record.length) left (by simp only [byteCount] at limit; omega)
          (fun record seen => widths record (by simp [seen])) event tail access touch

private theorem allows_descriptor {base : Addr} {s : State} {records : Events} {accepted : Nat}
    {event : Event} (seen : event ∈ Copy.ARM64.validationEvents (callee base) (slot s 16) (wordJob records accepted))
    {access : DataAccess} (touched : access ∈ event.2) : accessAllowed s records accepted access := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp seen
  obtain ⟨off, member, rfl⟩ := List.mem_map.mp touched
  have offsets : Copy.ARM64.jobReadOffset site = some off := by
    cases found : Copy.ARM64.jobReadOffset site with
    | none => simp [found] at member
    | some value => simpa [found] using (show off = value by simpa [found] using member).symm
  have size : (16 + off.toNat) + 8 ≤ 80 := by
    unfold Copy.ARM64.jobReadOffset at offsets
    repeat' split at offsets
    all_goals cases offsets <;> decide
  have addr : slot s 16 + off = slot s (16 + off.toNat) := by
    rw [slot, slot, BitVec.ofNat_add, BitVec.add_assoc]
    simp
  rw [addr]
  exact allowed_stack size false

private theorem allows_payload {base s records accepted}
    (entry : Entry base s records accepted) {event : Event}
    (seen : event ∈ Copy.ARM64.mixedEvents (callee base) (sourceAddress s records accepted)
      (partAddress s) (retainedCount records accepted)) {access : DataAccess}
    (touched : access ∈ event.2) : accessAllowed s records accepted access := by
  have ⟨source, dest⟩ := addresses_nat entry
  have stateFit := entry.stateExtent
  have full := entry.valid.1
  have counts := count_conservation records accepted
  have srcFit : (sourceAddress s records accepted).toNat + retainedCount records accepted < 2^64 := by
    rw [source]
    unfold retainedCount
    omega
  have dstFit : (partAddress s).toNat + retainedCount records accepted < 2^64 := by
    rw [dest]
    unfold retainedCount
    omega
  have allowed := Copy.ARM64.mixedAccess srcFit dstFit seen touched
  intro i
  have region := allowed i.val i.isLt
  have equality : BitVec.ofNat 64 (access.address.toNat + i.val) = access.address + BitVec.ofNat 64 i.val := by
    simp [BitVec.ofNat_add]
  rw [← equality]
  apply Or.inr
  cases w : access.write
  · apply Or.inr
    apply natMember
    change Copy.Within (stateAddress s).toNat (partOffset + capacity) _
    simp only [w, Bool.false_eq_true, if_false] at region
    rw [source] at region
    unfold retainedCount at region
    unfold Copy.Within at region ⊢
    omega
  · simp only [w, if_true] at region
    exact Or.inr (natMember region)

theorem trace_allowed {base s records accepted} (entry : Entry base s records accepted) :
    ∀ event ∈ trace base s records accepted, ∀ access ∈ event.2, accessAllowed s records accepted access := by
  intro event seen access touched
  have fit := entry.valid.1
  have counts := count_conservation records accepted
  have retainedFit : retainedCount records accepted < 2^64 := by
    unfold capacity at fit
    unfold retainedCount
    omega
  simp only [trace, copyTrace, Copy.ARM64.outcomeEvents, Copy.ARM64.exitEvents, Copy.ARM64.exitFor,
    List.mem_append] at seen
  rcases seen with (((setup | scan) | prep) | validation | payload | exit) | returned
  · exact allowed_setup setup touched
  · exact allowed_scan base s records accepted records 0 accepted (by simpa using fit) (fun record member => (entry.valid.2 record member).1)
      event scan access touched
  · exact allowed_prepare prep touched
  · exact allows_descriptor validation touched
  · apply allows_payload entry _ touched
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt retainedFit] using payload
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at exit
    rcases exit with rfl | rfl <;> exact False.elim (List.not_mem_nil touched)
  · exact allowed_return returned touched

end Libp2p.QEvDrop.ARM64
