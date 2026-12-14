import Proofs.MsIsARM64Descriptor

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem partRegion {whole : Region} (wholeFit : whole.Valid) (off n : Nat)
    (fits : off + n ≤ whole.size) :
    let r : Region := ⟨whole.base + BitVec.ofNat 64 off, n⟩
    r.Valid ∧ ∀ a, r.Contains a → whole.Contains a := by
  change whole.base.toNat + whole.size ≤ 2^64 at wholeFit
  by_cases atEnd : whole.base.toNat + off = 2^64
  · have zero : n = 0 := by omega
    subst n
    simp only [Region.Valid, Region.Contains, Nat.add_zero]
    exact ⟨by omega, fun a h => False.elim (Nat.not_lt_of_ge h.1 h.2)⟩
  · have addr : (whole.base + BitVec.ofNat 64 off).toNat = whole.base.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by
        have low := whole.base.isLt
        omega), Nat.mod_eq_of_lt (by omega)]
    simp only [Region.Valid, Region.Contains, addr]
    exact ⟨by omega, fun a h => ⟨by omega, by omega⟩⟩


theorem compareRegion (base : Address) : (⟨callee base, 92⟩ : Region) ∈ codeRegions base := by
  simp [codeRegions]

theorem leafRegion (base : Address) :
    (⟨ByteComparison.ARM64.callee (callee base), 144⟩ : Region) ∈ codeRegions base := by
  simp [codeRegions]

theorem returnRegion (base : Address) : (⟨base, 80⟩ : Region) ∈ codeRegions base := by
  simp [codeRegions]

theorem slotAdjacent (s : State) (i j : Nat) :
    stackWord s i + BitVec.ofNat 64 (8 * j) = stackWord s (i + j) := by
  unfold stackWord
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem jobPart {base : Address} {s : State} (e : Entry base s) (n : Nat) (fits : 32 + n ≤ 80) :
    (⟨stackWord s 4, n⟩ : Region).Valid ∧
      ∀ a, (⟨stackWord s 4, n⟩ : Region).Contains a → (protectedStack s).Contains a :=
  partRegion (stackValid e) 32 n fits

theorem leftPart {base : Address} {s : State} (e : Entry base s) :
    (leftRegion s).Valid ∧ ∀ a, (leftRegion s).Contains a → (recordRegion s).Contains a :=
  partRegion e.recordValid 24 bufferBytes (show 24 + 136 ≤ 160 by decide)

theorem callFrame (base : Address) (s : State) :
    ByteComparison.ARM64.frameBase (calleeInput base s) = (protectedStack s).base := by
  change s.sp - 64#64 + (-16#64) = s.sp - 80#64
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem callAgrees {base : Address} {s : State} (e : Entry base s) {r : Region}
    (fit : r.Valid) (listed : r ∈ [recordRegion s, lengthRegion s, rightRegion s] ++ codeRegions base) :
    Agree (calleeInput base s).mem s.mem r.base r.size := by
  have stackListed : r ∈ [recordRegion s, lengthRegion s, rightRegion s, resultRegion s] ++ codeRegions base := by
    simp only [List.mem_cons, List.cons_append, List.nil_append] at listed ⊢
    rcases listed with h | h | h | h <;> simp [h]
  change Agree (written s 9) s.mem r.base r.size
  exact writtenAgree (stackSeparate e stackListed fit) (outputSeparate e listed fit)

theorem callStackApart {base : Address} {s : State} (e : Entry base s) {r : Region}
    (fit : r.Valid)
    (listed : r ∈ [recordRegion s, lengthRegion s, rightRegion s, resultRegion s] ++ codeRegions base) :
    Disjoint r.base r.size (ByteComparison.ARM64.frameBase (calleeInput base s)) 16 := by
  rw [callFrame]
  intro a fromRegion ⟨i, hi, addr⟩
  exact stackSeparate e listed fit a fromRegion ⟨i, by omega, addr⟩

theorem jobStackApart (base : Address) (s : State) :
    Disjoint (stackWord s 4) 48 (ByteComparison.ARM64.frameBase (calleeInput base s)) 16 := by
  rw [callFrame]
  intro a j ⟨i, hi, eq⟩
  exact MplexHeader.partition (left := 32) (right := 48) (by decide) a ⟨i, by omega, eq⟩ j

theorem jobOutputApart {base : Address} {s : State} (e : Entry base s) :
    Disjoint (stackWord s 4) 48 (output s) 8 := by
  intro a job out
  have fit := jobPart e 48 (by decide)
  exact e.framePrivate (resultRegion s) (by simp) a
    (fit.2 a (spanContains fit.1 job)) (spanContains e.resultValid out)

theorem callDescriptorRegions {base : Address} {s : State} (e : Entry base s)
    (size : (count s).toNat ≤ maximumComparedBytes) :
    ByteEquality.ARM64.leftRegion (calleeInput base s) = leftRegion s ∧
    ByteEquality.ARM64.rightRegion (calleeInput base s) = rightRegion s := by
  unfold ByteEquality.ARM64.leftRegion ByteEquality.ARM64.rightRegion
  rw [descriptorAtCall e]
  exact ⟨rfl, by unfold rightRegion; rw [if_pos size]; rfl⟩

theorem leafDescriptor {base : Address} {s : State} (e : Entry base s) :
    ByteEquality.ARM64.descriptor (ByteComparison.ARM64.leafInput (callee base) (calleeInput base s)) =
      ⟨136, header s, count s, 0, held s - header s⟩ := by
  exact descriptorAtCall e

theorem returnsApart {base : Address} {s : State} (e : Entry base s) :
    (∀ i : ByteComparison.ARM64.Site,
      resume base ≠ ByteComparison.ARM64.pcAt (callee base) i) ∧
    (∀ i : ByteEquality.ARM64.Site,
      resume base ≠ ByteEquality.ARM64.pcAt (ByteComparison.ARM64.callee (callee base)) i) := by
  have wrapper := spanContains (e.validCode _ (returnRegion base))
    (show Span base 80 (resume base) from ⟨68, by decide, rfl⟩)
  have dis := e.codeDisjoint
  simp only [codeRegions, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false] at dis
  constructor
  · intro i same
    exact dis.1 _ (Or.inl rfl) _ wrapper (spanContains (e.validCode _ (compareRegion base))
      ⟨4 * i.val, by change 4 * i.val < 92; have := i.isLt; omega, same⟩)
  · intro i same
    exact dis.1 _ (Or.inr rfl) _ wrapper (spanContains (e.validCode _ (leafRegion base))
      ⟨4 * i.val, by change 4 * i.val < 144; have := i.isLt; omega, same⟩)

theorem callReadable {base : Address} {s : State} (e : Entry base s) (j : Fin 10) :
    (calleeInput base s).mem.canRead (stackWord s j.val) 8 = true :=
  writtenReadable s 9 _ _ (e.stackReadable j)

theorem callWritable {base : Address} {s : State} (e : Entry base s) (j : Fin 10) :
    (calleeInput base s).mem.canWrite (stackWord s j.val) 8 = true :=
  (writtenWritable s 9 _ _).trans (e.stackWritable j)

theorem compareEntry {base : Address} {s : State} (e : Entry base s)
    (size : (count s).toNat ≤ maximumComparedBytes) :
    ByteComparison.ARM64.Entry (callee base) (calleeInput base s) := by
  let c := callee base
  let l := ByteComparison.ARM64.callee c
  let v := calleeInput base s
  let u := ByteComparison.ARM64.leafInput c v
  let cmp : Region := ⟨c, 92⟩
  let leaf : Region := ⟨l, 144⟩
  have cmpListed : cmp ∈ codeRegions base := compareRegion base
  have leafListed : leaf ∈ codeRegions base := leafRegion base
  have cmpFit := e.validCode cmp cmpListed
  have leafFit := e.validCode leaf leafListed
  have cmpAgree := callAgrees e cmpFit (List.mem_append_right _ cmpListed)
  have leafAgree := callAgrees e leafFit (List.mem_append_right _ leafListed)
  have compareImage : ByteComparison.ARM64.ImageLoaded c v.mem :=
    ByteComparison.ARM64.Agree.comparisonImage cmpAgree e.compare
  have leafImage : ByteEquality.ARM64.ImageLoaded l u.mem :=
    ByteComparison.ARM64.Agree.equalImage leafAgree e.bytes
  have part := callDescriptorRegions e size
  have left : ByteEquality.ARM64.leftRegion u = leftRegion s := by
    unfold ByteEquality.ARM64.leftRegion
    change ({ base := u.readReg64 .x1, size := (ByteEquality.ARM64.descriptor u).leftExtent.toNat } : Region) = _
    rw [show ByteEquality.ARM64.descriptor u = _ from leafDescriptor e]
    rfl
  have right : ByteEquality.ARM64.rightRegion u = rightRegion s := by
    unfold ByteEquality.ARM64.rightRegion
    change ({ base := u.readReg64 .x2, size := (ByteEquality.ARM64.descriptor u).rightExtent.toNat } : Region) = _
    rw [show ByteEquality.ARM64.descriptor u = _ from leafDescriptor e]
    unfold rightRegion
    rw [if_pos size]
    rfl
  have stackRead (n : Fin 6) :
      v.mem.canRead (stackWord s 4 + BitVec.ofNat 64 (8 * n.val)) 8 = true := by
    rw [slotAdjacent]
    exact callReadable e ⟨4 + n.val, by have := n.isLt; omega⟩
  have stackLow : 16 ≤ v.sp.toNat := by
    change 16 ≤ (s.sp - 64#64).toNat
    have h : (64#64 : Address) ≤ s.sp := by change 64 ≤ s.sp.toNat; have := e.stackLower; omega
    rw [BitVec.toNat_sub_of_le h]
    change 16 ≤ s.sp.toNat - 64
    have := e.stackLower
    omega
  have outLeft : (resultRegion s).Disjoint (leftRegion s) :=
    fun a o input => e.resultPrivate (recordRegion s) (by simp) a o ((leftPart e).2 a input)
  have outJob : (resultRegion s).Disjoint ⟨stackWord s 4, 40⟩ :=
    fun a o j => e.framePrivate (resultRegion s) (by simp) a ((jobPart e 40 (by decide)).2 a j) o
  have outCode := outputSeparate e (List.mem_append_right _ leafListed) leafFit
  have leftGrant : ∀ j < (leftRegion s).size, u.mem.canRead (leftBase s + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => writtenReadable s 9 _ _ (e.leftReadable j hj)
  have rightGrant : ∀ j < (rightRegion s).size, u.mem.canRead (rightBase s + BitVec.ofNat 64 j) 1 = true :=
    fun j hj => writtenReadable s 9 _ _ (e.rightReadable j hj)
  have leftAlign : (leftBase s).toNat % 8 = 0 := by
    unfold leftBase
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((record s).toNat + 24) % 8 = 0
    have := e.recordAligned
    omega
  have jobAlign : (stackWord s 4).toNat % 8 = 0 := by
    rw [stackAt s 4 (by decide), BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((frameEnd s).toNat + 16) % 8 = 0
    have := frameAligned e
    omega
  have leafEntry : ByteEquality.ARM64.Entry l u := by
    refine {
      pc := (BitVec.add_zero _).symm, live := e.live, image := leafImage
      returnOutside := ?_, stackAlign := frameAligned e, jobAlign := jobAlign
      leftAlign := leftAlign, rightAlign := e.rightAligned, outputAlign := e.resultAligned
      jobFit := (jobPart e 40 (by decide)).1, leftFit := ?_, rightFit := ?_, outputFit := e.resultValid
      outputApartJob := outJob, outputApartLeft := ?_, outputApartRight := ?_, outputApartImage := ?_
      jobRead := ?_
      leftRead := ?_, rightRead := ?_, outputWrite := (writtenWritable s 9 _ _).trans e.resultWritable }
    · intro i same
      have dis := e.codeDisjoint
      simp only [codeRegions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at dis
      exact dis.2.1 _ rfl _ (spanContains cmpFit ⟨84, by change 84 < 92; decide, rfl⟩)
        (spanContains leafFit ⟨4 * i.val, by change 4 * i.val < 144; have := i.isLt; omega,
          show ByteComparison.ARM64.pcAt c 21 = _ from same⟩)
    · rw [left]
      exact (leftPart e).1
    · rw [right]
      exact e.rightValid
    · rw [left]
      exact outLeft
    · rw [right]
      exact e.resultPrivate (rightRegion s) (by simp)
    · intro i j k hk same
      apply outCode (ByteEquality.ARM64.pcAt l i + BitVec.ofNat 64 j.val)
      · change Span l 144 _
        simp only [ByteEquality.ARM64.pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega, rfl⟩
      · exact ⟨k, hk, same⟩
    · refine ⟨?_, stackRead 1, stackRead 2, stackRead 3, stackRead 4⟩
      have first : v.mem.canRead (stackWord s 4 + 0#64) 8 = true := stackRead 0
      rwa [BitVec.add_zero] at first
    · rw [left]
      exact leftGrant
    · rw [right]
      exact rightGrant
  refine {
    pc := (BitVec.add_zero _).symm, image := compareImage, leaf := leafEntry
    outside := (returnsApart e).1, outsideLeaf := (returnsApart e).2
    frameNonwrap := stackLow, descriptorFit := (jobPart e 48 (by decide)).1
    rightLengthRead := stackRead 5, frameReads := ?_, frameWrites := ?_,
    frameApartJob := jobStackApart base s, frameApartLeft := ?_, frameApartRight := ?_
    frameApartOutput := callStackApart e e.resultValid (by simp)
    frameApartImage := callStackApart e cmpFit (List.mem_append_right _ cmpListed)
    frameApartLeaf := callStackApart e leafFit (List.mem_append_right _ leafListed)
    outputApartImage := outputSeparate e (List.mem_append_right _ cmpListed) cmpFit
    outputApartJob := jobOutputApart e }
  · change v.mem.canRead (ByteComparison.ARM64.frameBase v) 8 = true ∧ _
    change v.mem.canRead (ByteComparison.ARM64.frameBase v) 8 = true ∧
      v.mem.canRead (ByteComparison.ARM64.frameBase v + 8#64) 8 = true
    rw [callFrame]
    have first : v.mem.canRead ((protectedStack s).base + 0#64) 8 = true := callReadable e 0
    rw [BitVec.add_zero] at first
    exact ⟨first, callReadable e 1⟩
  · change v.mem.canWrite (ByteComparison.ARM64.frameBase v) 8 = true ∧ _
    change v.mem.canWrite (ByteComparison.ARM64.frameBase v) 8 = true ∧
      v.mem.canWrite (ByteComparison.ARM64.frameBase v + 8#64) 8 = true
    rw [callFrame]
    have first : v.mem.canWrite ((protectedStack s).base + 0#64) 8 = true := callWritable e 0
    rw [BitVec.add_zero] at first
    exact ⟨first, callWritable e 1⟩
  · change Disjoint (leftBase s) (ByteEquality.ARM64.leftRegion v).size
      (ByteComparison.ARM64.frameBase v) 16
    rw [part.1]
    intro a input scratch
    exact callStackApart e e.recordValid (by simp) a (subspan (show 24 + 136 ≤ 160 by decide) input) scratch
  · change Disjoint (rightBase s) (ByteEquality.ARM64.rightRegion v).size
      (ByteComparison.ARM64.frameBase v) 16
    rw [part.2]
    exact callStackApart e e.rightValid (by simp)

end Libp2p.MsIs.ARM64
