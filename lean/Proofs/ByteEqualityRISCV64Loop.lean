import Proofs.ByteEqualityRISCV64FramedSteps

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (DataAccess GPR Word)

private theorem loopByte {p : Placement} {s : Machine} {a : Address} :
    extend_value true (mappedBytes (p.view s) a 1) = ((p.view s).byteAt a).zeroExtend 64 := by
  rfl

set_option maxHeartbeats 2400000 in
theorem Frame.loopPass {p : Placement} {base left right : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {count diff : Word}
    (frame : Frame p output s t) (boundary : Boundary p s base inputs output)
    (code : InvocationCode p base s) (pc : t.regs.get? .PC = some (sitePC base 16))
    (leftReg : GPR.source.get t = some left) (rightReg : GPR.dest.get t = some right)
    (countReg : GPR.sourceOffset.get t = some count) (diffReg : GPR.mode.get t = some diff)
    (positive : count ≠ 0) (leftSpan : ∃ r ∈ inputs, Span r left 1)
    (rightSpan : ∃ r ∈ inputs, Span r right 1) :
    ∃ u, LocalLog p base inputs output loopSites (loopEvents base left right) t u ∧
      Frame p output s u ∧ u.regs.get? .PC = some (sitePC base 16) ∧ u.mem = t.mem ∧
      GPR.source.get u = some (left + 1) ∧ GPR.dest.get u = some (right + 1) ∧
      GPR.sourceOffset.get u = some (count + (-1)) ∧
      GPR.mode.get u = some (diff ||| (((p.view t).byteAt left).zeroExtend 64 ^^^
        ((p.view t).byteAt right).zeroExtend 64)) := by
  have positiveBits : count ≠ 0#64 := positive
  let a := fallthrough base 16 t
  obtain ⟨branch, frameBranch⟩ := frame.branchCompareZero boundary code pc
    (left := .sourceOffset) .loopExit countReg
  have stepA : LocalAt p base inputs output 16 t a := by simpa [testedState, a, positiveBits] using branch
  have frameA : Frame p output s a := by simpa [testedState, a, positiveBits] using frameBranch
  have pcA : a.regs.get? .PC = some (sitePC base 17) := by
    unfold a fallthrough
    rw [read_put, sequentialTarget, sitePC, sitePC, BitVec.add_assoc]
    rfl
  have getA (r : GPR) : r.get a = r.get t := by
    simp [a, fallthrough, Libp2p.ByteEquality.RISCV64.staged, GPR.getPC, GPR.getNext]
  let x := ((p.view t).byteAt left).zeroExtend 64
  let b := linearState base 17 .count x a
  obtain ⟨loadLeft, frameB⟩ := frameA.payload boundary code pcA (src := .source)
    (dst := .count) .left ((getA _).trans leftReg) leftSpan rfl
  have stepB : LocalAt p base inputs output 17 a b := by
    rw [loopByte] at loadLeft frameB
    exact loadLeft
  have keepB : Frame p output s b := by rw [loopByte] at frameB; exact frameB
  have pcB : b.regs.get? .PC = some (sitePC base 18) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have getB {r : GPR} (different : r ≠ .count) : r.get b = r.get t :=
    (linearOther different ..).trans (getA _)
  let y := ((p.view t).byteAt right).zeroExtend 64
  let c := linearState base 18 .destOffset y b
  obtain ⟨loadRight, frameC⟩ := keepB.payload boundary code pcB (src := .dest)
    (dst := .destOffset) .right ((getB (by decide)).trans rightReg) rightSpan rfl
  have stepC : LocalAt p base inputs output 18 b c := by rw [loopByte] at loadRight; exact loadRight
  have keepC : Frame p output s c := by rw [loopByte] at frameC; exact frameC
  have pcC : c.regs.get? .PC = some (sitePC base 19) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have xC : GPR.count.get c = some x := by rw [linearOther (by decide : GPR.count ≠ .destOffset)]; exact linearGet ..
  have yC : GPR.destOffset.get c = some y := linearGet ..
  let d := linearState base 19 .count (x ^^^ y) c
  obtain ⟨stepD, frameD⟩ := keepC.binary boundary code pcC
    (left := .count) (right := .destOffset) (dst := .count) .difference xC yC rfl
  have pcD : d.regs.get? .PC = some (sitePC base 20) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have getD {r : GPR} (dx : r ≠ .count) (dy : r ≠ .destOffset) : r.get d = r.get t := by
    rw [linearOther dx, linearOther dy]
    exact getB dx
  let d' := diff ||| (x ^^^ y)
  let e := linearState base 20 .mode d' d
  obtain ⟨stepE, frameE⟩ := frameD.binary boundary code pcD
    (left := .mode) (right := .count) (dst := .mode) .accumulate
    ((getD (by decide) (by decide)).trans diffReg) (linearGet ..) rfl
  have pcE : e.regs.get? .PC = some (sitePC base 21) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have getE {r : GPR} (dx : r ≠ .count) (dy : r ≠ .destOffset) (da : r ≠ .mode) :
      r.get e = r.get t := (linearOther da ..).trans (getD dx dy)
  let f := linearState base 21 .source (left + 1) e
  obtain ⟨stepF, frameF⟩ := frameE.immediate boundary code pcE
    (src := .source) (dst := .source) .nextLeft
    ((getE (by decide) (by decide) (by decide)).trans leftReg) rfl
  have pcF : f.regs.get? .PC = some (sitePC base 22) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have rightF : GPR.dest.get f = some right := by
    rw [linearOther (by decide : GPR.dest ≠ .source)]
    exact (getE (by decide) (by decide) (by decide)).trans rightReg
  let g := linearState base 22 .dest (right + 1) f
  obtain ⟨stepG, frameG⟩ := frameF.immediate boundary code pcF
    (src := .dest) (dst := .dest) .nextRight rightF rfl
  have pcG : g.regs.get? .PC = some (sitePC base 23) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have countG : GPR.sourceOffset.get g = some count := by
    rw [linearOther (by decide : GPR.sourceOffset ≠ .dest), linearOther (by decide : GPR.sourceOffset ≠ .source)]
    exact (getE (by decide) (by decide) (by decide)).trans countReg
  let h := linearState base 23 .sourceOffset (count + (-1)) g
  obtain ⟨stepH, frameH⟩ := frameG.immediate boundary code pcG
    (src := .sourceOffset) (dst := .sourceOffset) .decrement countG rfl
  have pcH : h.regs.get? .PC = some (sitePC base 24) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  let u := branchState base 24 16 h
  have stepU := (frameH.context boundary code).localJump boundary pcH JumpBack.byte
  have frameU := frameH.branch base 24 16
  have getU (r : GPR) : r.get u = r.get h := by simp [u, branchState, Libp2p.ByteEquality.RISCV64.staged, GPR.getPC, GPR.getNext]
  have accessL : accessAt a 17 = [⟨left, 1, false⟩] := by
    change (match (rX_bits (.Regidx 11)).run a with
      | .ok v _ => [DataAccess.mk (v + 0) 1 false] | .error _ _ => []) = _
    erw [GPR.source.read ((getA _).trans leftReg)]
    simp
  have accessR : accessAt b 18 = [⟨right, 1, false⟩] := by
    change (match (rX_bits (.Regidx 12)).run b with
      | .ok v _ => [DataAccess.mk (v + 0) 1 false] | .error _ _ => []) = _
    erw [GPR.dest.read ((getB (by decide)).trans rightReg)]
    simp
  refine ⟨u, ?_, frameU, read_put _ _ _, rfl, ?_, ?_, ?_, ?_⟩
  · exact (LocalLog.single stepA rfl).append ((LocalLog.single stepB accessL).append
      ((LocalLog.single stepC accessR).append ((LocalLog.single stepD rfl).append
      ((LocalLog.single stepE rfl).append ((LocalLog.single stepF rfl).append
      ((LocalLog.single stepG rfl).append ((LocalLog.single stepH rfl).append
      (LocalLog.single stepU rfl))))))))
  · rw [getU, linearOther (by decide : GPR.source ≠ .sourceOffset), linearOther (by decide : GPR.source ≠ .dest)]
    exact linearGet ..
  · rw [getU, linearOther (by decide : GPR.dest ≠ .sourceOffset)]
    exact linearGet ..
  · rw [getU]
    exact linearGet ..
  · rw [getU, linearOther (by decide : GPR.mode ≠ .sourceOffset), linearOther (by decide : GPR.mode ≠ .dest),
        linearOther (by decide : GPR.mode ≠ .source)]
    exact linearGet ..

end Libp2p.ByteEquality.RISCV64
