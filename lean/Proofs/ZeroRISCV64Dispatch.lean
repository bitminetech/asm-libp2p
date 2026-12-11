import Proofs.ZeroRISCV64Repeat

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word)

def wide (offset : Word) : Bool := decide (offset &&& 7#64 = 0#64)

def dispatchSites (offset : Word) : List Index :=
  [6, 7, 8] ++ if wide offset then [9] else []

set_option maxHeartbeats 1200000 in
theorem Frame.dispatch {p : Placement} {base dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base 6)) {offset count : Word}
    (state : GPR.source.get t = some dst) (off : GPR.destOffset.get t = some offset)
    (remain : GPR.sourceOffset.get t = some count) :
    ∃ u, LocalAccess p base inputs output (dispatchSites offset) [] t u ∧ Frame p output s u ∧
      u.regs.get? .PC = some (sitePC base (head (wide offset))) ∧
      GPR.source.get u = some (dst + offset) ∧ GPR.sourceOffset.get u = some count ∧
      u.mem = t.mem ∧ (wide offset = true → GPR.count.get u = some 8) := by
  let ptr := dst + offset
  let bits := offset &&& 7#64
  let a := linearState base 6 .source ptr t
  obtain ⟨first, frameA⟩ := frame.binary boundary code pc
    (left := .source) (right := .destOffset) (dst := .source) .formDestination state off rfl
  have pcA : a.regs.get? .PC = some (sitePC base 7) := linearPC (nextSite rfl)
  have offA : GPR.destOffset.get a = some offset :=
    (linearOther (by decide : GPR.destOffset ≠ .source) ..).trans off
  let b := linearState base 7 .destOffset bits a
  obtain ⟨second, frameB⟩ := frameA.immediate boundary code pcA
    (src := .destOffset) (dst := .destOffset) .mask offA rfl
  have pcB : b.regs.get? .PC = some (sitePC base 8) := linearPC (nextSite rfl)
  have regB : GPR.destOffset.get b = some bits := linearGet ..
  have ptrB : GPR.source.get b = some ptr := by
    rw [linearOther (by decide : GPR.source ≠ .destOffset)]
    exact linearGet ..
  have countB : GPR.sourceOffset.get b = some count := by
    rw [linearOther (by decide : GPR.sourceOffset ≠ .destOffset), linearOther (by decide : GPR.sourceOffset ≠ .source)]
    exact remain
  obtain ⟨test, frameC⟩ := frameB.branchCompareZero boundary code pcB
    (left := .destOffset) Branch.unaligned regB
  let c := testedState base 8 15 (decide (bits ≠ 0)) b
  have prefixPath := (LocalRun.step first (.step second (.single test))).accessFree
    (quiet3 (by exact True.intro) (by exact True.intro) (by exact True.intro))
  have same (q : GPR) : q.get c = q.get b := testedState_get
  by_cases aligned : bits = 0
  · have yes : wide offset = true := decide_eq_true aligned
    have next : c = fallthrough base 8 b := by simp only [c, testedState, decide_eq_true_eq, if_neg (show ¬ (bits ≠ 0) from fun h => h aligned)]
    have pcC : c.regs.get? .PC = some (sitePC base 9) := by
      rw [next, fallthrough, read_put, nextSite (by decide : (siteAt 8).offset + (siteAt 8).encoding.width = (siteAt 9).offset)]
    let u := linearState base 9 .count 8 c
    have last := (frameC.context boundary code).localLiteral boundary pcC
      (dst := .count) Immediate.eight
    have stop : LocalAt p base inputs output 9 c u := by
      change LocalAt p base inputs output 9 c (linearState base 9 .count (0#64 + 8) c) at last
      simpa only [BitVec.zero_add] using last
    have trail := prefixPath.append ((LocalRun.single stop).accessFree (quiet1 True.intro))
    refine ⟨u, ?_, frameC.linear _ _ _ _ rfl, ?_, ?_, ?_, ?_, fun _ => linearGet ..⟩
    · simpa only [dispatchSites, yes, if_true] using trail
    · rw [yes]; exact linearPC (nextSite rfl)
    · rw [linearOther (by decide : GPR.source ≠ .count), same]; exact ptrB
    · rw [linearOther (by decide : GPR.sourceOffset ≠ .count), same]; exact countB
    · rw [show u.mem = c.mem by rfl, next]; rfl
  · have no : wide offset = false := decide_eq_false aligned
    have next : c = branchState base 8 15 b := by simp only [c, testedState, decide_eq_true_eq, if_pos aligned]
    refine ⟨c, ?_, frameC, ?_, (same _).trans ptrB, (same _).trans countB, ?_,
      fun h => by rw [no] at h; cases h⟩
    · simpa only [dispatchSites, no, Bool.false_eq_true, if_false, List.append_nil] using prefixPath
    · rw [no, next]; exact read_put _ _ _
    · rw [next]; rfl

end Libp2p.Zero.RISCV64
