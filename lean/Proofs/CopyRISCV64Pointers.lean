import Proofs.CopyRISCV64Descriptor

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem formPointers {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {src dst srcOffset dstOffset : Word}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 21))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (sourceOffset : GPR.sourceOffset.get t = some srcOffset)
    (destinationOffset : GPR.destOffset.get t = some dstOffset) :
    ∃ u, LocalRun p base inputs output [21, 22] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base 23) ∧ u.mem = t.mem ∧
      GPR.source.get u = some (src + srcOffset) ∧ GPR.dest.get u = some (dst + dstOffset) ∧
      (∀ q : GPR, q ≠ .source → q ≠ .dest → q.get u = q.get t) := by
  let a := linearState base 21 .source (src + srcOffset) t
  obtain ⟨one, frameA⟩ := frame.binary boundary code pc
    (left := .source) (right := .sourceOffset) (dst := .source) Binary.formSource source sourceOffset
  have pcA : a.regs.get? .PC = some (sitePC base 22) := by
    unfold a linearState
    rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  have destA : GPR.dest.get a = some dst :=
    (linearState_getOther (by decide : GPR.dest ≠ GPR.source)).trans destination
  have offsetA : GPR.destOffset.get a = some dstOffset :=
    (linearState_getOther (by decide : GPR.destOffset ≠ GPR.source)).trans destinationOffset
  obtain ⟨two, frameB⟩ := frameA.binary boundary code pcA
    (left := .dest) (right := .destOffset) (dst := .dest) Binary.formDestination destA offsetA
  let b := linearState base 22 .dest (dst + dstOffset) a
  refine ⟨b, .step one (.single two), frameB, ?_, rfl, ?_, linearState_get, ?_⟩
  · unfold b linearState
    rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  · simp only [b, a, linearState_getOther (by decide : GPR.source ≠ GPR.dest), linearState_get]
  · intro q srcApart dstApart
    simp only [b, a, linearState_getOther dstApart, linearState_getOther srcApart]

def alignmentMask (src dst : Word) : Word := (src ||| dst) &&& 7

theorem alignmentCheck {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {src dst : Word}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 23))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst) :
    ∃ u, LocalRun p base inputs output [23, 24, 25] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base (if alignmentMask src dst ≠ 0 then 34 else 26)) ∧
      u.mem = t.mem ∧ (∀ q : GPR, q ≠ .scratch → q.get u = q.get t) := by
  let a := linearState base 23 .scratch (src ||| dst) t
  obtain ⟨one, frameA⟩ := frame.binary boundary code pc
    (left := .source) (right := .dest) (dst := .scratch) Binary.alignment source destination
  have pcA : a.regs.get? .PC = some (sitePC base 24) := by
    unfold a linearState
    rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  obtain ⟨two, frameB⟩ := frameA.immediate boundary code pcA
    (src := .scratch) (dst := .scratch) Immediate.mask linearState_get
  let b := linearState base 24 .scratch (alignmentMask src dst) a
  have pcB : b.regs.get? .PC = some (sitePC base 25) := by
    unfold b linearState
    rw [read_put]
    simp only [sitePC, sequentialTarget, BitVec.add_assoc]
    rfl
  obtain ⟨three, frameC⟩ := frameB.branchCompareZero boundary code pcB
    (left := .scratch) Branch.unaligned linearState_get
  refine ⟨_, .step one (.step two (.single three)), frameC, ?_, ?_, ?_⟩
  · split <;> rename_i h
    all_goals unfold alignmentMask at h
    · simp only [testedState, decide_eq_true h, if_true, branchState]
      exact read_put _ _ _
    · simp only [testedState, decide_eq_false h, Bool.false_eq_true, if_false, fallthrough]
      rw [read_put]
      simp only [sitePC, sequentialTarget, BitVec.add_assoc]
      rfl
  · unfold testedState
    split <;> rfl
  · intro q apart
    simp only [testedState_get, linearState_getOther apart]

end Libp2p.Copy.RISCV64
