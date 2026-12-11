import Proofs.ByteEqualityRISCV64Finish
import Proofs.ByteEqualityRISCV64Repeat

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word)
open Libp2p.VarintPut.RISCV64 (patchWord patchWord_mem_congr)

set_option maxHeartbeats 2800000 in
theorem call {p : Placement} {base target job left right out : Address} {s : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : s.regs.get? .PC = some (sitePC base 0)) (link : s.regs.get? .x1 = some target)
    (even : Sail.BitVec.access target 0 = 0#1) (arg : GPR.descriptor.get s = some job)
    (leftReg : GPR.source.get s = some left) (rightReg : GPR.dest.get s = some right)
    (outReg : s.regs.get? .x13 = some out) (reads : DescriptorReads inputs job)
    (span : Span output out 8) (aligned : out.toNat % 8 = 0)
    (range : let j := readJob p s job; j.toJob.Valid →
      PairReadable inputs (left + j.leftOffset) (right + j.rightOffset) 0 j.count.toNat) :
    let j := readJob p s job
    let diff := foldDifference p s (left + j.leftOffset) (right + j.rightOffset) 0 j.count.toNat 0
    ∃ u, LocalLog p base inputs output (callSites j) (callEvents base job left right out j) s u ∧
      Frame p output s u ∧ u.regs.get? .PC = some target ∧
      GPR.descriptor.get u = some (if j.toJob.Valid then 0 else 1) ∧
      (if j.toJob.Valid then
        u.mem = (patchWord s (p.physical out) (if diff = 0 then 1 else 0)).mem ∧
          GPR.count.get u = some 0 ∧ GPR.destOffset.get u = some 0 ∧ GPR.mode.get u = some 0
       else u.mem = s.mem) := by
  let j := readJob p s job
  let diff := foldDifference p s (left + j.leftOffset) (right + j.rightOffset) 0 j.count.toNat 0
  change ∃ u, LocalLog p base inputs output (callSites j) (callEvents base job left right out j) s u ∧
    Frame p output s u ∧ u.regs.get? .PC = some target ∧
    GPR.descriptor.get u = some (if j.toJob.Valid then 0 else 1) ∧
    (if j.toJob.Valid then
      u.mem = (patchWord s (p.physical out) (if diff = 0 then 1 else 0)).mem ∧
      GPR.count.get u = some 0 ∧ GPR.destOffset.get u = some 0 ∧ GPR.mode.get u = some 0
    else u.mem = s.mem)
  obtain ⟨a, front, frameA, memA, argA, rightA, afterLeft⟩ :=
    prepareLeft boundary code pc arg leftReg rightReg reads
  change (if leftOffsetBad j ∨ leftCountBad j then a.regs.get? .PC = some (sitePC base 32)
    else a.regs.get? .PC = some (sitePC base 7) ∧ GPR.source.get a = some (left + j.leftOffset) ∧
      GPR.sourceOffset.get a = some j.count) at afterLeft
  by_cases badLeft : leftOffsetBad j ∨ leftCountBad j
  · rw [if_pos badLeft] at afterLeft
    have invalid : ¬j.toJob.Valid := fun good => badLeft.elim
      (valid_iff_guards j |>.mp good |>.1) (valid_iff_guards j |>.mp good |>.2.1)
    obtain ⟨u, tail, framed, returned, status, mem⟩ :=
      frameA.reject boundary code afterLeft ((frameA.stable.1.registers .x1 rfl).trans link) even
    refine ⟨u, ?_, framed, returned, by simpa only [if_neg invalid] using status,
      by simpa only [if_neg invalid] using mem.trans memA⟩
    simpa only [callSites, callEvents, setupSites_split, if_pos badLeft, if_neg invalid, List.append_nil]
      using front.append tail
  · rw [if_neg badLeft] at afterLeft
    obtain ⟨b, middle, frameB, memB, afterRight⟩ :=
      prepareRight boundary code frameA memA afterLeft.1 argA afterLeft.2.1 rightA afterLeft.2.2 reads
    change (if rightOffsetBad j ∨ rightCountBad j then b.regs.get? .PC = some (sitePC base 32)
      else b.regs.get? .PC = some (sitePC base 16) ∧ GPR.source.get b = some (left + j.leftOffset) ∧
        GPR.dest.get b = some (right + j.rightOffset) ∧ GPR.sourceOffset.get b = some j.count ∧
        GPR.mode.get b = some 0) at afterRight
    have setup := front.append middle
    by_cases badRight : rightOffsetBad j ∨ rightCountBad j
    · rw [if_pos badRight] at afterRight
      have invalid : ¬j.toJob.Valid := fun good => badRight.elim
        (valid_iff_guards j |>.mp good |>.2.2.1) (valid_iff_guards j |>.mp good |>.2.2.2)
      obtain ⟨u, tail, framed, returned, status, mem⟩ :=
        frameB.reject boundary code afterRight ((frameB.stable.1.registers .x1 rfl).trans link) even
      refine ⟨u, ?_, framed, returned, by simpa only [if_neg invalid] using status,
        by simpa only [if_neg invalid] using mem.trans memB⟩
      simpa only [callSites, callEvents, setupSites_split, if_neg badLeft, if_neg invalid, List.map_append]
        using setup.append tail
    · rw [if_neg badRight] at afterRight
      have valid : j.toJob.Valid := (valid_iff_guards j).mpr
        ⟨fun h => badLeft (.inl h), fun h => badLeft (.inr h),
         fun h => badRight (.inl h), fun h => badRight (.inr h)⟩
      obtain ⟨c, body, frameC, pcC, memC, countC, diffC⟩ :=
        frameB.repeatPass 0 j.count.toNat boundary code afterRight.1
          (by simpa using afterRight.2.1) (by simpa using afterRight.2.2.1)
          afterRight.2.2.2.1 afterRight.2.2.2.2 rfl (range valid)
      have views : p.view b = p.view s := by
        cases b
        cases s
        simp_all [Placement.view]
      rw [foldDifference_view views] at diffC
      obtain ⟨u, finish, framed, returned, status, mem, clears⟩ :=
        frameC.succeed boundary code pcC link outReg even span aligned countC diffC
      refine ⟨u, ?_, framed, returned, by simpa only [if_pos valid] using status, ?_⟩
      · simpa only [callSites, callEvents, setupSites_split, if_neg badLeft, if_pos valid, List.map_append]
          using setup.append (body.append finish)
      · rw [if_pos valid]
        exact ⟨mem.trans (patchWord_mem_congr _ _ _ _ (memC.trans memB)), clears⟩

end Libp2p.ByteEquality.RISCV64
