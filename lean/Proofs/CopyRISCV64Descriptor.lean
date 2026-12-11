import Proofs.CopyRISCV64FramedSteps

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def descriptorWord (p : Placement) (s : Machine) (job : Address) (offset : BitVec 12) : Word :=
  extend_value false (mappedBytes (p.view s) (job + sign_extend (m := 64) offset) 8)

def descriptorAccess (job : Address) (offset : BitVec 12) : DataAccess :=
  ⟨job + sign_extend (m := 64) offset, 8, false⟩

def DescriptorReads (inputs : List Region) (job : Address) : Prop :=
  ∀ offset : BitVec 12, offset ∈ [0, 8, 16, 24, 32, 40] →
    let a := job + sign_extend (m := 64) offset
    (∃ r ∈ inputs, Span r a 8) ∧ a.toNat % 8 = 0

theorem destinationPrefix {p : Placement} {base job : Address} {s : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : s.regs.get? .PC = some (sitePC base 0)) (arg : GPR.descriptor.get s = some job)
    (reads : DescriptorReads inputs job) :
    ∃ t, LocalAccess p base inputs output [0, 1, 2] ([40, 32, 16].map (descriptorAccess job)) s t ∧ Frame p output s t ∧
      t.regs.get? .PC = some (sitePC base 3) ∧ t.mem = s.mem ∧
      GPR.count.get t = some (descriptorWord p s job 40) ∧
      GPR.destOffset.get t = some (descriptorWord p s job 32) ∧
      GPR.scratch.get t = some (descriptorWord p s job 16) ∧
      (∀ q : GPR, q ≠ .count → q ≠ .destOffset → q ≠ .scratch → q.get t = q.get s) := by
  let a := linearState base 0 .count (descriptorWord p s job 40) s
  let b := linearState base 1 .destOffset (descriptorWord p s job 32) a
  let c := linearState base 2 .scratch (descriptorWord p s job 16) b
  have read40 := reads 40 (by simp)
  obtain ⟨one, frameA⟩ := (Frame.refl p output s).load boundary code pc
    (ptr := .descriptor) (dst := .count) LoadSite.count arg rfl read40.1 (fun _ => read40.2)
  have pcA : a.regs.get? .PC = some (sitePC base 1) := by
    unfold a linearState
    rw [read_put]
    simp only [sequentialTarget, sitePC, BitVec.add_assoc]
    rfl
  have argA : GPR.descriptor.get a = some job :=
    (linearState_getOther (by decide : GPR.descriptor ≠ GPR.count)).trans arg
  have read32 := reads 32 (by simp)
  obtain ⟨two, frameB⟩ := frameA.load boundary code pcA
    (ptr := .descriptor) (dst := .destOffset) LoadSite.destinationOffset argA rfl read32.1 (fun _ => read32.2)
  have pcB : b.regs.get? .PC = some (sitePC base 2) := by
    unfold b linearState
    rw [read_put]
    simp only [sequentialTarget, sitePC, BitVec.add_assoc]
    rfl
  have argB : GPR.descriptor.get b = some job :=
    (linearState_getOther (by decide : GPR.descriptor ≠ GPR.destOffset)).trans argA
  have read16 := reads 16 (by simp)
  obtain ⟨three, frameC⟩ := frameB.load boundary code pcB
    (ptr := .descriptor) (dst := .scratch) LoadSite.stateExtent argB rfl read16.1 (fun _ => read16.2)
  have trace := (LocalAccess.single one (loadAccess (ptr := .descriptor) (dst := .count) LoadSite.count arg)).append
    ((LocalAccess.single two (loadAccess (ptr := .descriptor) (dst := .destOffset) LoadSite.destinationOffset argA)).append
    (LocalAccess.single three (loadAccess (ptr := .descriptor) (dst := .scratch) LoadSite.stateExtent argB)))
  refine ⟨c, trace, frameC, ?_, rfl, ?_, ?_, linearState_get, ?_⟩
  · unfold c linearState
    rw [read_put]
    simp only [sequentialTarget, sitePC, BitVec.add_assoc]
    rfl
  · simp only [c, b, a, linearState_getOther (by decide : GPR.count ≠ GPR.scratch),
      linearState_getOther (by decide : GPR.count ≠ GPR.destOffset), linearState_get]
  · simp only [c, b, linearState_getOther (by decide : GPR.destOffset ≠ GPR.scratch), linearState_get]
  · intro q count destOffset scratch
    simp only [c, b, a, linearState_getOther scratch, linearState_getOther destOffset,
      linearState_getOther count]

theorem modePrefix {p : Placement} {base job : Address} {s t : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t)
    (pc : t.regs.get? .PC = some (sitePC base 6)) (arg : GPR.descriptor.get t = some job)
    (reads : DescriptorReads inputs job) :
    ∃ u, LocalAccess p base inputs output [6, 7, 8] ([24, 8, 0].map (descriptorAccess job)) t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 9) ∧ u.mem = t.mem ∧
      GPR.sourceOffset.get u = some (descriptorWord p t job 24) ∧
      GPR.scratch.get u = some (descriptorWord p t job 8) ∧
      GPR.mode.get u = some (descriptorWord p t job 0) ∧
      (∀ q : GPR, q ≠ .sourceOffset → q ≠ .scratch → q ≠ .mode → q.get u = q.get t) := by
  let a := linearState base 6 .sourceOffset (descriptorWord p t job 24) t
  let b := linearState base 7 .scratch (descriptorWord p t job 8) a
  let c := linearState base 8 .mode (descriptorWord p t job 0) b
  have read24 := reads 24 (by simp)
  obtain ⟨one, frameA⟩ := frame.load boundary code pc
    (ptr := .descriptor) (dst := .sourceOffset) LoadSite.sourceOffset arg rfl read24.1 (fun _ => read24.2)
  have pcA : a.regs.get? .PC = some (sitePC base 7) := by
    unfold a linearState
    rw [read_put]
    simp only [sequentialTarget, sitePC, BitVec.add_assoc]
    rfl
  have argA : GPR.descriptor.get a = some job :=
    (linearState_getOther (by decide : GPR.descriptor ≠ GPR.sourceOffset)).trans arg
  have read8 := reads 8 (by simp)
  obtain ⟨two, frameB⟩ := frameA.load boundary code pcA
    (ptr := .descriptor) (dst := .scratch) LoadSite.sourceExtent argA rfl read8.1 (fun _ => read8.2)
  have pcB : b.regs.get? .PC = some (sitePC base 8) := by
    unfold b linearState
    rw [read_put]
    simp only [sequentialTarget, sitePC, BitVec.add_assoc]
    rfl
  have argB : GPR.descriptor.get b = some job :=
    (linearState_getOther (by decide : GPR.descriptor ≠ GPR.scratch)).trans argA
  have read0 := reads 0 (by simp)
  obtain ⟨three, frameC⟩ := frameB.load boundary code pcB
    (ptr := .descriptor) (dst := .mode) LoadSite.mode argB rfl read0.1 (fun _ => read0.2)
  have trace := (LocalAccess.single one (loadAccess (ptr := .descriptor) (dst := .sourceOffset) LoadSite.sourceOffset arg)).append
    ((LocalAccess.single two (loadAccess (ptr := .descriptor) (dst := .scratch) LoadSite.sourceExtent argA)).append
    (LocalAccess.single three (loadAccess (ptr := .descriptor) (dst := .mode) LoadSite.mode argB)))
  refine ⟨c, trace, frameC, ?_, rfl, ?_, ?_, linearState_get, ?_⟩
  · unfold c linearState
    rw [read_put]
    simp only [sequentialTarget, sitePC, BitVec.add_assoc]
    rfl
  · simp only [c, b, a, linearState_getOther (by decide : GPR.sourceOffset ≠ GPR.mode),
      linearState_getOther (by decide : GPR.sourceOffset ≠ GPR.scratch), linearState_get]
  · simp only [c, b, linearState_getOther (by decide : GPR.scratch ≠ GPR.mode), linearState_get]
  · intro q count destOffset scratch
    simp only [c, b, a, linearState_getOther scratch, linearState_getOther destOffset,
      linearState_getOther count]

def destinationCheckTrace (extent offset : Word) : List Index :=
  if extent.toNat < offset.toNat then [3] else [3, 4, 5]

theorem destinationCheck {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {extent offset count : Word}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 3))
    (knownExtent : GPR.scratch.get t = some extent)
    (knownOffset : GPR.destOffset.get t = some offset)
    (knownCount : GPR.count.get t = some count) :
    ∃ u, LocalRun p base inputs output (destinationCheckTrace extent offset) t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base
        (if extent.toNat < offset.toNat ∨ (extent - offset).toNat < count.toNat then 43 else 6)) ∧
      u.mem = t.mem ∧ (∀ q : GPR, q ≠ .scratch → q.get u = q.get t) := by
  obtain ⟨one, frameA⟩ := frame.branchCompare boundary code pc
    (left := .scratch) (right := .destOffset) Branch.destinationOffset knownExtent knownOffset
  by_cases short : extent.toNat < offset.toNat
  · rw [destinationCheckTrace, if_pos short]
    have actual : LocalAt p base inputs output 3 t (branchState base 3 43 t) := by
      simpa only [testedState, decide_eq_true short, if_true] using one
    refine ⟨branchState base 3 43 t, .single actual, frame.branch base 3 43, ?_, rfl, ?_⟩
    · rw [if_pos (Or.inl short)]
      exact read_put _ _ _
    · intro q _
      exact branchState_get
  · rw [destinationCheckTrace, if_neg short]
    let a := fallthrough base 3 t
    have first : LocalAt p base inputs output 3 t a := by
      simpa only [testedState, decide_eq_false short, Bool.false_eq_true, if_false] using one
    have framed : Frame p output s a := by
      simpa only [testedState, decide_eq_false short, Bool.false_eq_true, if_false] using frameA
    have pcA : a.regs.get? .PC = some (sitePC base 4) := by
      unfold a fallthrough
      rw [read_put]
      simp only [sequentialTarget, sitePC, BitVec.add_assoc]
      rfl
    have same (q : GPR) : q.get a = q.get t := by
      simp only [a, fallthrough, GPR.getPC, staged, GPR.getNext]
    obtain ⟨two, frameB⟩ := framed.binary boundary code pcA
      (left := .scratch) (right := .destOffset) (dst := .scratch) Binary.remainingDestination
      ((same _).trans knownExtent) ((same _).trans knownOffset)
    let b := linearState base 4 .scratch (extent - offset) a
    have pcB : b.regs.get? .PC = some (sitePC base 5) := by
      unfold b linearState
      rw [read_put]
      simp only [sequentialTarget, sitePC, BitVec.add_assoc]
      rfl
    have countB : GPR.count.get b = some count :=
      (linearState_getOther (by decide : GPR.count ≠ GPR.scratch)).trans ((same _).trans knownCount)
    obtain ⟨three, frameC⟩ := frameB.branchCompare boundary code pcB
      (left := .scratch) (right := .count) Branch.destinationCount linearState_get countB
    refine ⟨_, .step first (.step two (.single three)), frameC, ?_, ?_, ?_⟩
    · simp only [short, false_or]
      split <;> rename_i h
      · simp only [testedState, decide_eq_true h, if_true, branchState]
        exact read_put _ _ _
      · simp only [testedState, decide_eq_false h, Bool.false_eq_true, if_false, fallthrough]
        rw [read_put]
        simp only [sequentialTarget, sitePC, BitVec.add_assoc]
        rfl
    · unfold testedState
      split <;> rfl
    · intro q apart
      simp only [testedState_get, linearState_getOther apart, same]

def sourceCheckTrace (extent offset : Word) : List Index :=
  if extent.toNat < offset.toNat then [18] else [18, 19, 20]

theorem sourceCheck {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {extent offset count : Word}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 18))
    (knownExtent : GPR.scratch.get t = some extent)
    (knownOffset : GPR.sourceOffset.get t = some offset)
    (knownCount : GPR.count.get t = some count) :
    ∃ u, LocalRun p base inputs output (sourceCheckTrace extent offset) t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base
        (if extent.toNat < offset.toNat ∨ (extent - offset).toNat < count.toNat then 43 else 21)) ∧
      u.mem = t.mem ∧ (∀ q : GPR, q ≠ .scratch → q.get u = q.get t) := by
  obtain ⟨one, frameA⟩ := frame.branchCompare boundary code pc
    (left := .scratch) (right := .sourceOffset) Branch.sourceOffset knownExtent knownOffset
  by_cases short : extent.toNat < offset.toNat
  · rw [sourceCheckTrace, if_pos short]
    have actual : LocalAt p base inputs output 18 t (branchState base 18 43 t) := by
      simpa only [testedState, decide_eq_true short, if_true] using one
    refine ⟨branchState base 18 43 t, .single actual, frame.branch base 18 43, ?_, rfl, ?_⟩
    · rw [if_pos (Or.inl short)]
      exact read_put _ _ _
    · intro q _
      exact branchState_get
  · rw [sourceCheckTrace, if_neg short]
    let a := fallthrough base 18 t
    have first : LocalAt p base inputs output 18 t a := by
      simpa only [testedState, decide_eq_false short, Bool.false_eq_true, if_false] using one
    have framed : Frame p output s a := by
      simpa only [testedState, decide_eq_false short, Bool.false_eq_true, if_false] using frameA
    have pcA : a.regs.get? .PC = some (sitePC base 19) := by
      unfold a fallthrough
      rw [read_put]
      simp only [sequentialTarget, sitePC, BitVec.add_assoc]
      rfl
    have same (q : GPR) : q.get a = q.get t := by
      simp only [a, fallthrough, GPR.getPC, staged, GPR.getNext]
    obtain ⟨two, frameB⟩ := framed.binary boundary code pcA
      (left := .scratch) (right := .sourceOffset) (dst := .scratch) Binary.remainingSource
      ((same _).trans knownExtent) ((same _).trans knownOffset)
    let b := linearState base 19 .scratch (extent - offset) a
    have pcB : b.regs.get? .PC = some (sitePC base 20) := by
      unfold b linearState
      rw [read_put]
      simp only [sequentialTarget, sitePC, BitVec.add_assoc]
      rfl
    have countB : GPR.count.get b = some count :=
      (linearState_getOther (by decide : GPR.count ≠ GPR.scratch)).trans ((same _).trans knownCount)
    obtain ⟨three, frameC⟩ := frameB.branchCompare boundary code pcB
      (left := .scratch) (right := .count) Branch.sourceCount linearState_get countB
    refine ⟨_, .step first (.step two (.single three)), frameC, ?_, ?_, ?_⟩
    · simp only [short, false_or]
      split <;> rename_i h
      · simp only [testedState, decide_eq_true h, if_true, branchState]
        exact read_put _ _ _
      · simp only [testedState, decide_eq_false h, Bool.false_eq_true, if_false, fallthrough]
        rw [read_put]
        simp only [sequentialTarget, sitePC, BitVec.add_assoc]
        rfl
    · unfold testedState
      split <;> rfl
    · intro q apart
      simp only [testedState_get, linearState_getOther apart, same]

theorem selectMode {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {mode : Word}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 9))
    (known : GPR.mode.get t = some mode) :
    ∃ u, LocalAt p base inputs output 9 t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base (if mode = 0 then 18 else 10)) ∧
      u.mem = t.mem ∧ (∀ q : GPR, q.get u = q.get t) := by
  obtain ⟨step, nextFrame⟩ := frame.branchCompareZero boundary code pc
    (left := .mode) Branch.modeZero known
  refine ⟨_, step, nextFrame, ?_, ?_, fun _ => testedState_get⟩
  · split <;> rename_i h
    · simp only [testedState, decide_eq_true h, if_true, branchState]
      exact read_put _ _ _
    · simp only [testedState, decide_eq_false h, Bool.false_eq_true, if_false, fallthrough]
      rw [read_put]
      simp only [sequentialTarget, sitePC, BitVec.add_assoc]
      rfl
  · unfold testedState
    split <;> rfl

theorem Frame.literal {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {i : Index} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base i))
    {dst : GPR} {op : Word → Word}
    (which : Immediate i (.Regidx 0) (.Regidx dst.index) op) :
    LocalAt p base inputs output i t (linearState base i dst (op 0) t) ∧
      Frame p output s (linearState base i dst (op 0) t) :=
  ⟨(frame.context boundary code).localLiteral boundary pc which, frame.linear _ _ _ _⟩

set_option maxHeartbeats 800000 in
theorem modeOneCheck {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {mode : Word}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 10))
    (known : GPR.mode.get t = some mode) :
    ∃ u, LocalRun p base inputs output [10, 11] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base (if mode ≠ 1 then 45 else 12)) ∧
      u.mem = t.mem ∧ (∀ q : GPR, q ≠ .value → q.get u = q.get t) := by
  let a := linearState base 10 .value 1 t
  have oneReady : LocalAt p base inputs output 10 t a ∧ Frame p output s a :=
    frame.literal boundary code pc (dst := .value) Immediate.modeOne
  have pcA : a.regs.get? .PC = some (sitePC base 11) := by
    unfold a linearState
    rw [read_put]
    simp only [sequentialTarget, sitePC, BitVec.add_assoc]
    rfl
  have modeA : GPR.mode.get a = some mode :=
    (linearState_getOther (by decide : GPR.mode ≠ GPR.value)).trans known
  obtain ⟨two, nextFrame⟩ := oneReady.2.branchCompare boundary code pcA
    (left := .mode) (right := .value) Branch.wrongMode modeA linearState_get
  refine ⟨_, .step oneReady.1 (.single two), nextFrame, ?_, ?_, ?_⟩
  · split <;> rename_i h
    · simp only [testedState, decide_eq_true h, if_true, branchState]
      exact read_put _ _ _
    · simp only [testedState, decide_eq_false h, Bool.false_eq_true, if_false, fallthrough]
      rw [read_put]
      simp only [sequentialTarget, sitePC, BitVec.add_assoc]
      rfl
  · unfold testedState
    split <;> rfl
  · intro q apart
    simp only [testedState_get, a, linearState_getOther apart]

theorem emptySourceCheck {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {extent : Word}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 12))
    (known : GPR.scratch.get t = some extent) :
    ∃ u, LocalAt p base inputs output 12 t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base (if extent ≠ 0 then 45 else 13)) ∧
      u.mem = t.mem ∧ (∀ q : GPR, q.get u = q.get t) := by
  obtain ⟨step, nextFrame⟩ := frame.branchCompareZero boundary code pc
    (left := .scratch) Branch.nonempty known
  refine ⟨_, step, nextFrame, ?_, ?_, fun _ => testedState_get⟩
  · split <;> rename_i h
    · simp only [testedState, decide_eq_true h, if_true, branchState]
      exact read_put _ _ _
    · simp only [testedState, decide_eq_false h, Bool.false_eq_true, if_false, fallthrough]
      rw [read_put]
      simp only [sequentialTarget, sitePC, BitVec.add_assoc]
      rfl
  · unfold testedState
    split <;> rfl

def overlapTrace (srcOffset dstOffset : Word) : List Index :=
  if dstOffset.toNat ≤ srcOffset.toNat then [13] else [13, 14, 15]

theorem overlapCheck {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {srcOffset dstOffset count : Word}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 13))
    (knownExtent : GPR.sourceOffset.get t = some srcOffset)
    (knownOffset : GPR.destOffset.get t = some dstOffset)
    (knownCount : GPR.count.get t = some count) :
    ∃ u, LocalRun p base inputs output (overlapTrace srcOffset dstOffset) t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base
        (if srcOffset.toNat < dstOffset.toNat ∧ (dstOffset - srcOffset).toNat < count.toNat then 45 else 16)) ∧
      u.mem = t.mem ∧ (∀ q : GPR, q ≠ .value → q.get u = q.get t) := by
  obtain ⟨one, frameA⟩ := frame.branchCompare boundary code pc
    (left := .sourceOffset) (right := .destOffset) Branch.ordered knownExtent knownOffset
  by_cases short : dstOffset.toNat ≤ srcOffset.toNat
  · rw [overlapTrace, if_pos short]
    have actual : LocalAt p base inputs output 13 t (branchState base 13 16 t) := by
      simpa only [testedState, decide_eq_true short, if_true] using one
    refine ⟨branchState base 13 16 t, .single actual, frame.branch base 13 16, ?_, rfl, ?_⟩
    · rw [if_neg (fun h => (Nat.not_lt_of_ge short) h.1)]
      exact read_put _ _ _
    · intro q _
      exact branchState_get
  · rw [overlapTrace, if_neg short]
    let a := fallthrough base 13 t
    have first : LocalAt p base inputs output 13 t a := by
      simpa only [testedState, decide_eq_false short, Bool.false_eq_true, if_false] using one
    have framed : Frame p output s a := by
      simpa only [testedState, decide_eq_false short, Bool.false_eq_true, if_false] using frameA
    have pcA : a.regs.get? .PC = some (sitePC base 14) := by
      unfold a fallthrough
      rw [read_put]
      simp only [sequentialTarget, sitePC, BitVec.add_assoc]
      rfl
    have same (q : GPR) : q.get a = q.get t := by
      simp only [a, fallthrough, GPR.getPC, staged, GPR.getNext]
    obtain ⟨two, frameB⟩ := framed.binary boundary code pcA
      (left := .destOffset) (right := .sourceOffset) (dst := .value) Binary.gap
      ((same _).trans knownOffset) ((same _).trans knownExtent)
    let b := linearState base 14 .value (dstOffset - srcOffset) a
    have pcB : b.regs.get? .PC = some (sitePC base 15) := by
      unfold b linearState
      rw [read_put]
      simp only [sequentialTarget, sitePC, BitVec.add_assoc]
      rfl
    have countB : GPR.count.get b = some count :=
      (linearState_getOther (by decide : GPR.count ≠ GPR.value)).trans ((same _).trans knownCount)
    obtain ⟨three, frameC⟩ := frameB.branchCompare boundary code pcB
      (left := .value) (right := .count) Branch.overlap linearState_get countB
    refine ⟨_, .step first (.step two (.single three)), frameC, ?_, ?_, ?_⟩
    · simp only [Nat.lt_of_not_ge short, true_and]
      split <;> rename_i h
      · simp only [testedState, decide_eq_true h, if_true, branchState]
        exact read_put _ _ _
      · simp only [testedState, decide_eq_false h, Bool.false_eq_true, if_false, fallthrough]
        rw [read_put]
        simp only [sequentialTarget, sitePC, BitVec.add_assoc]
        rfl
    · unfold testedState
      split <;> rfl
    · intro q apart
      simp only [testedState_get, linearState_getOther apart, same]

theorem withinSource {p : Placement} {base job dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 16))
    (arg : GPR.descriptor.get t = some job) (state : GPR.dest.get t = some dst)
    (reads : DescriptorReads inputs job) :
    ∃ u, LocalAccess p base inputs output [16, 17] [descriptorAccess job 16] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 18) ∧ u.mem = t.mem ∧
      GPR.source.get u = some dst ∧ GPR.scratch.get u = some (descriptorWord p t job 16) ∧
      (∀ q : GPR, q ≠ .source → q ≠ .scratch → q.get u = q.get t) := by
  let a := linearState base 16 .source dst t
  have move : LocalAt p base inputs output 16 t a := by
    exact (frame.context boundary code).localMoveState boundary pc state
  have frameA : Frame p output s a := frame.linear base 16 .source dst
  have pcA : a.regs.get? .PC = some (sitePC base 17) := by
    unfold a linearState
    rw [read_put]
    simp only [sequentialTarget, sitePC, BitVec.add_assoc]
    rfl
  have argA : GPR.descriptor.get a = some job :=
    (linearState_getOther (by decide : GPR.descriptor ≠ GPR.source)).trans arg
  have read16 := reads 16 (by simp)
  obtain ⟨load, nextFrame⟩ := frameA.load boundary code pcA (ptr := .descriptor)
    (dst := .scratch) LoadSite.withinExtent argA rfl read16.1 (fun _ => read16.2)
  let b := linearState base 17 .scratch (descriptorWord p t job 16) a
  have trace := (LocalAccess.single move (freeAccess_eq (show AccessFree 16 from trivial) t)).append
    (LocalAccess.single load (loadAccess (ptr := .descriptor) (dst := .scratch) LoadSite.withinExtent argA))
  refine ⟨b, trace, nextFrame, ?_, rfl, ?_, linearState_get, ?_⟩
  · unfold b linearState
    rw [read_put]
    simp only [sequentialTarget, sitePC, BitVec.add_assoc]
    rfl
  · simp only [b, a, linearState_getOther (by decide : GPR.source ≠ GPR.scratch), linearState_get]
  · intro q source scratch
    simp only [b, a, linearState_getOther scratch, linearState_getOther source]

end Libp2p.Copy.RISCV64
