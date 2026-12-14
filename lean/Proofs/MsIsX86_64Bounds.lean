import Proofs.MsIsX86_64Effects

namespace Libp2p.MsIs.X86_64

open X86 Discv5.Baseline
open ByteEquality.X86_64 (Access Fits access)
open MplexHeader (Span)

private theorem widen {a : Access} {r g : Region} (fit : Fits r a)
    (inside : ∀ x, r.Contains x → g.Contains x) : Fits g a := by
  intro i hi
  obtain ⟨noWrap, lo, upper⟩ := fit i hi
  let b := a.2.1 + BitVec.ofNat 64 i
  have toNat : b.toNat = a.2.1.toNat + i := by
    change (a.2.1 + BitVec.ofNat 64 i).toNat = a.2.1.toNat + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : a.2.1.toNat + i < 2^64)]
  have contained := inside b (by exact ⟨toNat ▸ lo, toNat ▸ upper⟩)
  rw [Region.Contains, toNat] at contained
  exact ⟨noWrap, contained⟩

private theorem partialWord {r : Region} (fit : r.Valid) (offset : Nat)
    (size : offset + 8 ≤ r.size) (write : Bool) :
    Fits r (write, r.base + BitVec.ofNat 64 offset, 8) := by
  intro i hi
  change r.base.toNat + r.size ≤ 2^64 at fit
  change i < 8 at hi
  have norm : (r.base + BitVec.ofNat 64 offset).toNat = r.base.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
      Nat.mod_eq_of_lt (by omega : r.base.toNat + offset < 2^64)]
  change _ + i < 2^64 ∧ r.base.toNat ≤ _ + i ∧ _ + i < r.base.toNat + r.size
  rw [norm]
  omega

private theorem comparatorGranted {base : Val} {s : Cpu} (entry : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) {a : Access}
    (inside : ByteComparison.X86_64.InBounds (calleeInput base s) a) : Granted s a := by
  let v := calleeInput base s
  have area : ByteComparison.X86_64.frameArea v = nestedLink s := by
    unfold ByteComparison.X86_64.frameArea nestedLink
    rw [compareStack s]
    rfl
  have l : ByteEquality.X86_64.leftRegion v = leftRegion s := by
    unfold ByteEquality.X86_64.leftRegion
    rw [show ByteEquality.X86_64.descriptor v = _ from callDescriptor base s]
    rfl
  have r : ByteEquality.X86_64.rightRegion v = rightRegion s := by
    unfold ByteEquality.X86_64.rightRegion
    rw [show ByteEquality.X86_64.descriptor v = _ from callDescriptor base s]
    simp [v, calleeInput, rightRegion, small]
  unfold ByteComparison.X86_64.InBounds at inside
  rcases inside with privateSlot | other
  · change Fits (ByteComparison.X86_64.frameArea v) a at privateSlot
    rw [area] at privateSlot
    exact Or.inl (widen privateSlot (innerPart entry).2)
  · unfold Granted
    by_cases isWrite : a.1
    · simp [isWrite] at other ⊢
      exact Or.inr other
    · simp [isWrite] at other ⊢
      rcases other with descriptor | left | right | link
      · exact Or.inl (widen (show Fits (jobRegion s) a from descriptor) (jobPart entry).2)
      · change Fits (ByteEquality.X86_64.leftRegion v) a at left
        rw [l] at left
        exact Or.inr (Or.inl (widen left (leftPart entry).2))
      · change Fits (ByteEquality.X86_64.rightRegion v) a at right
        rw [r] at right
        exact Or.inr (Or.inr (Or.inr right))
      · exact Or.inl (widen (show Fits (linkRegion s) a from link) (linkPart entry).2)

private theorem wrapperGranted {base : Val} {s : Cpu} (entry : Entry base s)
    (j : Nat) {a : Access} (seen : a ∈ access (wrapperObserve base s j)) : Granted s a := by
  have output : Fits (resultRegion s) (true, s.regs.rcx, 8) := by
    simpa only [resultRegion, BitVec.add_zero] using partialWord entry.resultValid 0 (by change 0 + 8 ≤ 8; decide) true
  have len : Fits (countRegion s) (false, s.regs.rdx, 8) := by
    simpa only [countRegion, BitVec.add_zero] using partialWord entry.countValid 0 (by change 0 + 8 ≤ 8; decide) false
  have word8 := partialWord entry.recordValid 8 (by change 8 + 8 ≤ 160; decide) false
  have word16 := partialWord entry.recordValid 16 (by change 16 + 8 ≤ 160; decide) false
  have stack (offset : Nat) (fit : offset + 8 ≤ 88) (write : Bool) :=
    partialWord (frame_valid entry) offset (show offset + 8 ≤ (frame s).size from fit) write
  have atJob : job s = (frame s).base + 24#64 := (frameOffset s 24 (by decide)).symm
  have atCall : callStack s = (frame s).base + 16#64 := (frameOffset s 16 (by decide)).symm
  have atRet : s.regs.rsp = (frame s).base + 80#64 := by
    rw [frameOffset s 80 (by decide)]
    simp
  unfold wrapperObserve access at seen
  split at seen <;> simp_all only [List.mem_cons, List.not_mem_nil, or_false, Option.toList_some,
    Option.toList_none, List.map_cons, List.map_nil, List.nil_append, List.append_nil]
  all_goals subst a
  · exact Or.inr (Or.inr (Or.inl len))
  · exact Or.inr output
  · exact Or.inr (Or.inl word16)
  · exact Or.inr (Or.inl word8)
  · apply Or.inl
    exact stack 24 (by decide) true
  · apply Or.inl
    rw [BitVec.add_assoc]
    exact stack 32 (by decide) true
  · apply Or.inl
    rw [BitVec.add_assoc]
    exact stack 40 (by decide) true
  · apply Or.inl
    rw [BitVec.add_assoc]
    exact stack 48 (by decide) true
  · apply Or.inl
    rw [BitVec.add_assoc]
    exact stack 56 (by decide) true
  · apply Or.inl
    rw [BitVec.add_assoc]
    exact stack 64 (by decide) true
  · apply Or.inl
    exact stack 16 (by decide) true
  · apply Or.inl
    exact stack 80 (by decide) false

theorem traceGranted {base : Val} {s : Cpu} (entry : Entry base s)
    {event : Event} (member : event ∈ trace base s) {a : Access} (seen : a ∈ access event) :
    Granted s a := by
  by_cases small : (count s).toNat ≤ maximumComparedBytes
  · simp only [trace, if_pos small, List.mem_append] at member
    rcases member with (front | middle) | suffix
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp front
      exact wrapperGranted entry j seen
    · rcases middle with wrapper | compare
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp wrapper
        exact wrapperGranted entry j seen
      · exact comparatorGranted entry small
          (ByteComparison.X86_64.trace_bounds (compareEntry entry small) compare seen)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at suffix
      rcases suffix with rfl | rfl | rfl
      · exact wrapperGranted entry 18 seen
      · exact wrapperGranted entry 19 seen
      · exact wrapperGranted entry 20 seen
  · simp only [trace, if_neg small, List.append_nil, List.mem_append] at member
    rcases member with front | suffix
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp front
      exact wrapperGranted entry j seen
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at suffix
      rcases suffix with rfl | rfl | rfl
      · exact wrapperGranted entry 18 seen
      · exact wrapperGranted entry 19 seen
      · exact wrapperGranted entry 20 seen

end Libp2p.MsIs.X86_64
