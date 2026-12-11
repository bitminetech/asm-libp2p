import Requirements.ZeroARM64Equal
import Proofs.ZeroARM64Schedule

namespace Libp2p.Zero.ARM64

open Arm64 Discv5.Baseline

theorem writes_member (wide : Bool) (start : Address) (n : Nat) {access : DataAccess}
    (member : access ∈ writes wide start n) :
    ∃ i < n, access = ⟨start + BitVec.ofNat 64 (width wide * i), width wide, true⟩ := by
  induction n generalizing start with
  | zero => cases member
  | succ n ih =>
    simp only [writes, List.mem_cons] at member
    rcases member with rfl | tail
    · exact ⟨0, by omega, by simp⟩
    · obtain ⟨i, bound, address⟩ := ih _ tail
      refine ⟨i + 1, by omega, ?_⟩
      rw [address, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm (width wide)]

private theorem withinStore {s : State} {extent off len : Nat}
    (fit : (stateRegion s extent).Valid) (bound : off + len ≤ extent) :
    InBounds s extent ⟨s.readReg64 .x1 + BitVec.ofNat 64 off, len, true⟩ := by
  intro i inside
  change i < len at inside
  change (s.readReg64 .x1).toNat + extent ≤ 2^64 at fit
  have room : (s.readReg64 .x1).toNat + off < 2^64 := by omega
  have addr : (s.readReg64 .x1 + BitVec.ofNat 64 off).toNat =
      (s.readReg64 .x1).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt room]
  change (s.readReg64 .x1 + BitVec.ofNat 64 off).toNat + i < 2^64 ∧
    (s.readReg64 .x1).toNat ≤ (s.readReg64 .x1 + BitVec.ofNat 64 off).toNat + i ∧
    (s.readReg64 .x1 + BitVec.ofNat 64 off).toNat + i < (s.readReg64 .x1).toNat + extent
  rw [addr]
  omega

private theorem withinLoad {s : State} {extent off : Nat}
    (fit : (descriptorRegion s).Valid) (bound : off + 8 ≤ 24) :
    InBounds s extent ⟨s.readReg64 .x0 + BitVec.ofNat 64 off, 8, false⟩ := by
  intro i inside
  change i < 8 at inside
  change (s.readReg64 .x0).toNat + 24 ≤ 2^64 at fit
  have room : (s.readReg64 .x0).toNat + off < 2^64 := by omega
  have addr : (s.readReg64 .x0 + BitVec.ofNat 64 off).toNat =
      (s.readReg64 .x0).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt room]
  change (s.readReg64 .x0 + BitVec.ofNat 64 off).toNat + i < 2^64 ∧
    (s.readReg64 .x0).toNat ≤ (s.readReg64 .x0 + BitVec.ofNat 64 off).toNat + i ∧
    (s.readReg64 .x0 + BitVec.ofNat 64 off).toNat + i < (s.readReg64 .x0).toNat + 24
  rw [addr]
  omega

set_option maxHeartbeats 1500000 in
theorem trace_bounds {base : Address} {s : State} {extent : Nat} (entry : Entry base s extent)
    (event : Event) (traced : event ∈ trace base s) (access : DataAccess) (seen : access ∈ event.2) :
    InBounds s extent access := by
  have member : access ∈ data (trace base s) :=
    List.mem_flatMap.mpr ⟨event, traced, seen⟩
  unfold trace at member
  rw [call_data entry.image entry.live entry.pc entry.descriptorRead entry.stateWrite] at member
  let j := descriptor s
  let start := s.readReg64 .x1 + j.offset
  change access ∈ callData (s.readReg64 .x0) start j at member
  unfold callData at member
  rcases List.mem_append.mp member with descriptors | writes
  · rcases List.mem_append.mp descriptors with first | job16
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with job0 | job8
      · subst access
        simpa using withinLoad (s := s) (extent := extent) (off := 0) entry.descriptorFit (by decide)
      · subst access
        exact withinLoad (s := s) (extent := extent) (off := 8) entry.descriptorFit (by decide)
    · split at job16
      · cases job16
      · simp only [List.mem_singleton] at job16
        subst access
        exact withinLoad (s := s) (extent := extent) (off := 16) entry.descriptorFit (by decide)
  · split at writes
    · rename_i good
      have accepted : valid j = true := good
      have enough := success_range ((valid_iff j).mp accepted)
      change j.offset.toNat + j.count.toNat ≤ j.extent.toNat at enough
      have matchExtent : j.extent.toNat = extent := entry.matchExtent
      let n := if j.offset &&& 7#64 = 0#64 then j.count.toNat / 8 else 0
      have bound : 8 * n ≤ j.count.toNat := by
        unfold n
        split <;> omega
      change access ∈ ARM64.writes true start n ++
        ARM64.writes false (start + BitVec.ofNat 64 (8 * n)) (j.count.toNat - n * 8) at writes
      rcases List.mem_append.mp writes with word | byte
      · obtain ⟨i, inside, rfl⟩ := writes_member true start n word
        have fits : j.offset.toNat + 8 * i + 8 ≤ extent := by omega
        have offset : BitVec.ofNat 64 j.offset.toNat = j.offset := by simp
        simpa only [BitVec.ofNat_add, offset, ← BitVec.add_assoc, width, if_true, start] using
          withinStore entry.stateFit fits
      · obtain ⟨i, inside, rfl⟩ := writes_member false _ _ byte
        have fits : j.offset.toNat + 8 * n + i + 1 ≤ extent := by omega
        have offset : BitVec.ofNat 64 j.offset.toNat = j.offset := by simp
        simpa only [BitVec.ofNat_add, offset, ← BitVec.add_assoc, width, Bool.false_eq_true,
          if_false, Nat.one_mul, start] using withinStore entry.stateFit fits
    · cases writes

end Libp2p.Zero.ARM64
