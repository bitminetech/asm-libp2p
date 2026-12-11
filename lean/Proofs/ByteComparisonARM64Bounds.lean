import Proofs.ByteComparisonARM64Schedule

namespace Libp2p.ByteComparison.ARM64

open Arm64
open Discv5.Baseline (Region)
open ByteEquality.ARM64 (Address Event DataAccess AccessFits)
open VarintLength.ARM64 (write64_outside write8_perm)

def jobArea (s : State) : Region := ⟨s.readReg64 .x0, 48⟩
def frameArea (s : State) : Region := ⟨frameBase s, 16⟩

def InBounds (s : State) (a : DataAccess) : Prop :=
  AccessFits (frameArea s) a ∨
    if a.write then AccessFits (ByteEquality.ARM64.resultRegion s) a
    else AccessFits (jobArea s) a ∨ AccessFits (ByteEquality.ARM64.leftRegion s) a ∨
      AccessFits (ByteEquality.ARM64.rightRegion s) a

private theorem add_fit {r : Region} {off width : Nat} (valid : r.Valid)
    (bound : off + width ≤ r.size) (i : Nat) (hi : i < width) :
    (r.base + BitVec.ofNat 64 off).toNat + i < 2^64 ∧
    r.base.toNat ≤ (r.base + BitVec.ofNat 64 off).toNat + i ∧
    (r.base + BitVec.ofNat 64 off).toNat + i < r.base.toNat + r.size := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  have room : r.base.toNat + off < 2 ^ 64 := by omega
  have addr : (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt room]
  rw [addr]
  omega

private theorem area_fit {r : Region} {off : Nat} {write : Bool}
    (valid : r.Valid) (bound : off + 8 ≤ r.size) :
    AccessFits r ⟨r.base + BitVec.ofNat 64 off, 8, write⟩ :=
  fun i hi => add_fit valid bound i hi

private theorem fits_frame {base : Address} {s : State} (entry : Entry base s) : (frameArea s).Valid := by
  change (frameBase s).toNat + 16 ≤ 2 ^ 64
  rw [frameBase, BitVec.toNat_add]
  change (s.sp.toNat + 18446744073709551600) % 18446744073709551616 + 16 ≤ 18446744073709551616
  have nonwrap := entry.frameNonwrap
  have bounds := s.sp.isLt
  have addr : (s.sp.toNat + 18446744073709551600) % 18446744073709551616 = s.sp.toNat - 16 := by omega
  rw [addr]
  omega

private theorem frame_fit {base : Address} {s : State} (entry : Entry base s) (write : Bool) :
    InBounds s ⟨frameBase s, 8, write⟩ ∧ InBounds s ⟨frameBase s + 8#64, 8, write⟩ := by
  exact ⟨Or.inl (by
    simpa only [frameArea, BitVec.add_zero] using
      area_fit (off := 0) (write := write) (fits_frame entry) (show 0 + 8 ≤ 16 from by decide)),
    Or.inl (area_fit (off := 8) (write := write) (fits_frame entry) (show 8 + 8 ≤ 16 from by decide))⟩

private theorem job_fit {base : Address} {s : State} (entry : Entry base s) (off : Nat)
    (fits : off + 8 ≤ 48) :
    InBounds s ⟨s.readReg64 .x0 + BitVec.ofNat 64 off, 8, false⟩ :=
  Or.inr (Or.inl (area_fit (r := jobArea s) entry.descriptorFit fits))

private theorem output_fit {base : Address} {s : State} (entry : Entry base s) :
    InBounds s ⟨s.readReg64 .x3, 8, true⟩ :=
  Or.inr (by
    simpa only [ByteEquality.ARM64.resultRegion, BitVec.add_zero] using
      area_fit (off := 0) (write := true) entry.leaf.outputFit (show 0 + 8 ≤ 8 from by decide))

private theorem side_bounds {base : Address} {s : State} (entry : Entry base s) (side : BoundsSide)
    {event : Event} {access : DataAccess} (found : event ∈ side.events base (ready base s))
    (seen : access ∈ event.2) : InBounds s access := by
  have pointer := ready_arg base s (arg := .x0) (by decide) (by decide) (by decide) (by decide)
  unfold BoundsSide.events at found
  rcases List.mem_append.mp found with head | tail
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl | rfl
    · change access ∈ [⟨(ready base s).readReg64 .x0 + side.offset, 8, false⟩,
        ⟨(ready base s).readReg64 .x0 + side.offset + 8#64, 8, false⟩] at seen
      rw [pointer] at seen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · cases side
        · change InBounds s ⟨s.readReg64 .x0 + 0#64, 8, false⟩
          exact job_fit entry 0 (by decide)
        · exact job_fit entry 16 (by decide)
      · cases side
        · change InBounds s ⟨s.readReg64 .x0 + 0#64 + 8#64, 8, false⟩
          rw [BitVec.add_zero]
          exact job_fit entry 8 (by decide)
        · change InBounds s ⟨s.readReg64 .x0 + 16#64 + 8#64, 8, false⟩
          rw [BitVec.add_assoc]
          exact job_fit entry 24 (by decide)
    · cases seen
    · cases seen
  · split at tail
    · cases tail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
      rcases tail with rfl | rfl <;> cases seen

private theorem callee_bounds {base : Address} {s : State} (entry : Entry base s)
    {event : Event} {access : DataAccess}
    (found : event ∈ ByteEquality.ARM64.trace (callee base) (atLeaf base s)) (seen : access ∈ event.2) :
    InBounds s access := by
  have bounds := ByteEquality.ARM64.trace_bounds (leaf_entry entry) found seen
  have a0 := atLeaf_arg base s (arg := .x0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a1 := atLeaf_arg base s (arg := .x1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a2 := atLeaf_arg base s (arg := .x2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a3 := atLeaf_arg base s (arg := .x3) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply Or.inr
  unfold ByteEquality.ARM64.InBounds at bounds
  by_cases write : access.write = true
  · rw [if_pos write] at bounds ⊢
    simpa only [ByteEquality.ARM64.resultRegion, a3] using bounds
  · rw [if_neg write] at bounds ⊢
    simp only [ByteEquality.ARM64.jobRegion, ByteEquality.ARM64.leftRegion, ByteEquality.ARM64.rightRegion,
      a0, a1, a2, atLeaf_descriptor entry] at bounds
    rcases bounds with loan | payload
    · apply Or.inl
      intro i hi
      obtain ⟨a, b, c⟩ := loan i hi
      change access.address.toNat + i < (s.readReg64 .x0).toNat + 40 at c
      exact ⟨a, b, by change access.address.toNat + i < (s.readReg64 .x0).toNat + 48; omega⟩
    · exact Or.inr payload

theorem trace_bounds {base : Address} {s : State} (entry : Entry base s)
    {event : Event} {access : DataAccess} (found : event ∈ invocationEvents base s)
    (seen : access ∈ event.2) : InBounds s access := by
  unfold invocationEvents at found
  simp only [List.mem_append] at found
  rcases found with ((start | lengths) | middle) | finish
  · simp only [frameEvents, List.mem_cons, List.not_mem_nil, or_false] at start
    rcases start with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · exact (frame_fit entry true).1
      · exact (frame_fit entry true).2
    · cases seen
  · simp only [lengthEvents, List.mem_cons, List.not_mem_nil, or_false] at lengths
    rcases lengths with rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · exact job_fit entry 32 (by decide)
      · exact job_fit entry 40 (by decide)
    · cases seen
    · cases seen
  · split at middle
    · rcases List.mem_append.mp middle with call | inner
      · rw [List.mem_singleton] at call
        subst event
        cases seen
      · exact callee_bounds entry inner seen
    · rcases List.mem_append.mp middle with bounds | result
      · unfold boundsEvents at bounds
        rcases List.mem_append.mp bounds with left | right
        · exact side_bounds entry .left left seen
        · split at right
          · cases right
          · exact side_bounds entry .right right seen
      · unfold mismatchEvents at result
        split at result
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at result
          rcases result with rfl | rfl | rfl
          · change access ∈ [⟨s.readReg64 .x3, 8, true⟩] at seen
            rw [List.mem_singleton] at seen
            subst access
            exact output_fit entry
          · cases seen
          · cases seen
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at result
          rcases result with rfl | rfl <;> cases seen
  · simp only [returnEvents, List.mem_cons, List.not_mem_nil, or_false] at finish
    rcases finish with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · exact (frame_fit entry false).1
      · exact (frame_fit entry false).2
    · cases seen

end Libp2p.ByteComparison.ARM64
