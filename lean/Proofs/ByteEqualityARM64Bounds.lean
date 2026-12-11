import Proofs.ByteEqualityARM64Call

namespace Libp2p.ByteEquality.ARM64

open Arm64 Discv5.Baseline

def AccessFits (r : Region) (a : DataAccess) : Prop :=
  ∀ i < a.count, a.address.toNat + i < 2 ^ 64 ∧
    r.base.toNat ≤ a.address.toNat + i ∧ a.address.toNat + i < r.base.toNat + r.size

private theorem accessFits {r : Region} {off width : Nat} {write : Bool}
    (valid : r.Valid) (bound : off + width ≤ r.size) :
    AccessFits r ⟨r.base + BitVec.ofNat 64 off, width, write⟩ := by
  intro i hi
  change i < width at hi
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  have room : r.base.toNat + off < 2 ^ 64 := by omega
  have addr : (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt room]
  change (r.base + BitVec.ofNat 64 off).toNat + i < 2^64 ∧
    r.base.toNat ≤ (r.base + BitVec.ofNat 64 off).toNat + i ∧
    (r.base + BitVec.ofNat 64 off).toNat + i < r.base.toNat + r.size
  rw [addr]
  change r.base.toNat + off + i < 2 ^ 64 ∧
    r.base.toNat ≤ r.base.toNat + off + i ∧ r.base.toNat + off + i < r.base.toNat + r.size
  omega

private theorem repeat_access {base left right : Address} {i n : Nat} {event : Event}
    {access : DataAccess} (found : event ∈ repeatEvents base left right i n)
    (seen : access ∈ event.2) :
    ∃ k, i ≤ k ∧ k < i + n ∧
      (access = ⟨left + BitVec.ofNat 64 k, 1, false⟩ ∨
       access = ⟨right + BitVec.ofNat 64 k, 1, false⟩) := by
  induction n generalizing i with
  | zero => cases found
  | succ n ih =>
    rw [repeatEvents, List.mem_append] at found
    rcases found with first | later
    · simp only [loopEvents, List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp_all only [List.not_mem_nil, List.mem_singleton]
      · exact ⟨i, Nat.le_refl _, by omega, Or.inl rfl⟩
      · exact ⟨i, Nat.le_refl _, by omega, Or.inr rfl⟩
    · obtain ⟨k, lo, hi, a⟩ := ih later
      exact ⟨k, by omega, by omega, a⟩

def InBounds (s : State) (a : DataAccess) : Prop :=
  if a.write then AccessFits (resultRegion s) a
  else AccessFits (jobRegion s) a ∨ AccessFits (leftRegion s) a ∨ AccessFits (rightRegion s) a

theorem trace_bounds {base : Address} {s : State} (entry : Entry base s)
    {event : Event} {access : DataAccess} (found : event ∈ trace base s)
    (seen : access ∈ event.2) : InBounds s access := by
  unfold trace callEvents at found
  rcases List.mem_append.mp found with setup | tail
  · obtain ⟨site, _, rfl⟩ := List.mem_map.mp setup
    change access ∈ (setupEvent base (s.readReg64 .x0) site).2 at seen
    unfold setupEvent at seen
    simp only at seen
    split at seen
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · apply Or.inl
        simpa [jobRegion] using (accessFits (off := 0) (width := 8) (write := false) entry.jobFit (by simp [jobRegion]))
      · exact Or.inl (accessFits (off := 8) (width := 8) (write := false) entry.jobFit (by simp [jobRegion]))
    · simp only [List.mem_singleton] at seen
      subst access
      exact Or.inl (accessFits (off := 32) (width := 8) (write := false) entry.jobFit (by simp [jobRegion]))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · exact Or.inl (accessFits (off := 16) (width := 8) (write := false) entry.jobFit (by simp [jobRegion]))
      · exact Or.inl (accessFits (off := 24) (width := 8) (write := false) entry.jobFit (by simp [jobRegion]))
    · cases seen
  · split at tail
    · rename_i good
      rcases List.mem_append.mp tail with loop | finish
      · obtain ⟨k, _, hi, addresses⟩ := repeat_access loop seen
        simp only [Nat.zero_add] at hi
        let j := descriptor s
        change k < j.count.toNat at hi
        have left : j.leftOffset.toNat + k + 1 ≤ (leftRegion s).size := by
          have bound := good.1
          change j.leftOffset.toNat + j.count.toNat ≤ (leftRegion s).size at bound
          omega
        have right : j.rightOffset.toNat + k + 1 ≤ (rightRegion s).size := by
          have bound := good.2
          change j.rightOffset.toNat + j.count.toNat ≤ (rightRegion s).size at bound
          omega
        rcases addresses with rfl | rfl
        · apply Or.inr ∘ Or.inl
          have word : BitVec.ofNat 64 j.leftOffset.toNat = j.leftOffset := by simp
          simpa only [BitVec.ofNat_add, word, ← BitVec.add_assoc, leftRegion, j] using
            accessFits (r := leftRegion s) (width := 1) (write := false) entry.leftFit left
        · apply Or.inr ∘ Or.inr
          have word : BitVec.ofNat 64 j.rightOffset.toNat = j.rightOffset := by simp
          simpa only [BitVec.ofNat_add, word, ← BitVec.add_assoc, rightRegion, j] using
            accessFits (r := rightRegion s) (width := 1) (write := false) entry.rightFit right
      · obtain ⟨site, _, rfl⟩ := List.mem_map.mp finish
        change access ∈ (if site = 27 then [⟨s.readReg64 .x3, 8, true⟩] else []) at seen
        split at seen
        · simp only [List.mem_singleton] at seen
          subst access
          simpa using accessFits (off := 0) (width := 8) (write := true) entry.outputFit (by simp [resultRegion])
        · cases seen
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp tail
      cases seen

end Libp2p.ByteEquality.ARM64
