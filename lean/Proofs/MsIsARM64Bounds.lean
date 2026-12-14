import Proofs.MsIsARM64Effects

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open ByteEquality.ARM64 (Event DataAccess AccessFits)

private theorem widen {a : DataAccess} {r g : Region} (fit : AccessFits r a)
    (inside : ∀ x, r.Contains x → g.Contains x) : AccessFits g a := by
  intro i hi
  obtain ⟨noWrap, lo, upper⟩ := fit i hi
  let b := a.address + BitVec.ofNat 64 i
  have toNat : b.toNat = a.address.toNat + i := by
    change (a.address + BitVec.ofNat 64 i).toNat = a.address.toNat + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : a.address.toNat + i < 2^64)]
  have contained := inside b (by exact ⟨toNat ▸ lo, toNat ▸ upper⟩)
  rw [Region.Contains, toNat] at contained
  exact ⟨noWrap, contained⟩

private theorem partialWord {r : Region} (fit : r.Valid) (offset : Nat)
    (size : offset + 8 ≤ r.size) (write : Bool) :
    AccessFits r ⟨r.base + BitVec.ofNat 64 offset, 8, write⟩ := by
  intro i hi
  change r.base.toNat + r.size ≤ 2^64 at fit
  change i < 8 at hi
  have norm : (r.base + BitVec.ofNat 64 offset).toNat = r.base.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
      Nat.mod_eq_of_lt (by omega : r.base.toNat + offset < 2^64)]
  change _ + i < 2^64 ∧ r.base.toNat ≤ _ + i ∧ _ + i < r.base.toNat + r.size
  rw [norm]
  omega


private theorem comparatorGranted {base : Address} {s : State} (entry : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) {a : DataAccess}
    (inside : ByteComparison.ARM64.InBounds (calleeInput base s) a) : Granted s a := by
  unfold ByteComparison.ARM64.InBounds at inside
  rcases inside with privateSlot | other
  · have narrow : AccessFits (⟨(protectedStack s).base, 16⟩ : Region) a := by
      simpa only [ByteComparison.ARM64.frameArea, callFrame] using privateSlot
    exact Or.inl (widen narrow (by simpa only [BitVec.add_zero] using
      (partRegion (stackValid entry) 0 16 (show 0 + 16 ≤ 80 by decide)).2))
  · unfold Granted
    by_cases isWrite : a.write
    · simp only [if_pos isWrite] at other ⊢
      exact Or.inr other
    · simp only [if_neg isWrite] at other ⊢
      rcases other with descriptor | left | right
      · exact Or.inl (widen descriptor (jobPart entry 48 (by decide)).2)
      · rw [(callDescriptorRegions entry small).1] at left
        exact Or.inr (Or.inl (widen left (leftPart entry).2))
      · rw [(callDescriptorRegions entry small).2] at right
        exact Or.inr (Or.inr (Or.inr right))

private theorem wrapperGranted {base : Address} {s : State} (entry : Entry base s)
    (j : Site) {a : DataAccess} (seen : a ∈ (wrapperObserve base s j).2) : Granted s a := by
  have out : AccessFits (resultRegion s) ⟨output s, 8, true⟩ := by
    simpa only [resultRegion, BitVec.add_zero] using partialWord entry.resultValid 0 (show 0 + 8 ≤ 8 by decide) true
  have len : AccessFits (lengthRegion s) ⟨length s, 8, false⟩ := by
    simpa only [lengthRegion, BitVec.add_zero] using partialWord entry.countValid 0 (show 0 + 8 ≤ 8 by decide) false
  have word8 := partialWord entry.recordValid 8 (show 8 + 8 ≤ 160 by decide) false
  have word16 := partialWord entry.recordValid 16 (show 16 + 8 ≤ 160 by decide) false
  have stack (i : Nat) (fits : 8 * i + 8 ≤ 80) (write : Bool) :
      AccessFits (protectedStack s) ⟨stackWord s i, 8, write⟩ :=
    partialWord (stackValid entry) (8 * i) fits write
  unfold wrapperObserve at seen
  dsimp only at seen
  split at seen <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  all_goals
    first | contradiction | subst a | rcases seen with rfl | rfl
  all_goals first
    | exact Or.inl (stack _ (by decide) _)
    | exact Or.inr out
    | exact Or.inr (Or.inr (Or.inl len))
    | exact Or.inr (Or.inl word8)
    | exact Or.inr (Or.inl word16)

theorem traceGranted {base : Address} {s : State} (entry : Entry base s)
    {e : Event} {a : DataAccess} (found : e ∈ trace base s) (seen : a ∈ e.2) : Granted s a := by
  unfold trace at found
  simp only [List.mem_append] at found
  rcases found with (start | middle) | finish
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp start
    exact wrapperGranted entry j seen
  · split at middle
    next small =>
      rcases List.mem_append.mp middle with body | compare
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp body
        exact wrapperGranted entry j seen
      · exact comparatorGranted entry small (ByteComparison.ARM64.trace_bounds (compareEntry entry small) compare seen)
    next => cases middle
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp finish
    exact wrapperGranted entry j seen

macro "sideCount" : term => do
  let pre := Lean.Name.num `_private.Proofs.ByteComparisonARM64Effects 0
  pure (Lean.mkIdent (pre ++ `Libp2p.ByteComparison.ARM64.side_count))

macro "mismatchCount" : term => do
  let pre := Lean.Name.num `_private.Proofs.ByteComparisonARM64Effects 0
  pure (Lean.mkIdent (pre ++ `Libp2p.ByteComparison.ARM64.mismatch_count))

theorem traceBound {base : Address} {s : State} (entry : Entry base s) :
    (trace base s).length ≤ 952 := by
  by_cases small : (count s).toNat ≤ maximumComparedBytes
  · let v := calleeInput base s
    let b := callee base
    have limit : (ByteComparison.ARM64.invocationEvents b v).length ≤ 36 + 7 * 128 := by
      by_cases matching : ByteComparison.ARM64.leftLength v = ByteComparison.ARM64.rightLength v
      · have bound := ByteComparison.ARM64.trace_count (compareEntry entry small)
        change (ByteComparison.ARM64.invocationEvents b v).length ≤ 36 +
          7 * (ByteComparison.ARM64.leftLength v).toNat at bound
        rw [matching, rightLengthAtCall entry] at bound
        change (count s).toNat ≤ 128 at small
        omega
      · have lengths : (ByteComparison.ARM64.boundsEvents b (ByteComparison.ARM64.ready b v)).length ≤ 10 := by
          unfold ByteComparison.ARM64.boundsEvents
          rw [List.length_append]
          have left := sideCount b (ByteComparison.ARM64.ready b v) ByteComparison.ARM64.BoundsSide.left
          have right := sideCount b (ByteComparison.ARM64.ready b v) ByteComparison.ARM64.BoundsSide.right
          split <;> (try simp only [List.length_nil]) <;> omega
        have tail := mismatchCount b v (ByteComparison.ARM64.outcome v).isSome
        simp only [ByteComparison.ARM64.invocationEvents, if_neg matching, List.length_append,
          ByteComparison.ARM64.frameEvents, ByteComparison.ARM64.lengthEvents,
          ByteComparison.ARM64.returnEvents, List.length_cons, List.length_nil]
        omega
    simp only [trace, if_pos small, List.length_append, List.length_map, List.length_cons, List.length_nil]
    change (ByteComparison.ARM64.invocationEvents (callee base) (calleeInput base s)).length ≤ _ at limit
    omega
  · simp [trace, small]

end Libp2p.MsIs.ARM64
