import Proofs.ByteEqualityRISCV64SetupSteps
import Proofs.Copy

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word)

def leftSites (j : Descriptor) : List Index :=
  [0, 1, 2] ++ if leftOffsetBad j then [] else [3, 4, 5] ++ if leftCountBad j then [] else [6]

def rightSites (j : Descriptor) : List Index :=
  [7, 8, 9] ++ if rightOffsetBad j then [] else
    [10, 11] ++ if rightCountBad j then [] else [12, 13, 14, 15]

theorem valid_iff_guards (j : Descriptor) :
    j.toJob.Valid ↔ ¬leftOffsetBad j ∧ ¬leftCountBad j ∧ ¬rightOffsetBad j ∧ ¬rightCountBad j := by
  change (j.leftOffset.toNat + j.count.toNat ≤ j.leftExtent.toNat ∧
    j.rightOffset.toNat + j.count.toNat ≤ j.rightExtent.toNat) ↔ _
  unfold leftOffsetBad leftCountBad rightOffsetBad rightCountBad
  constructor
  · intro valid
    have left : j.leftOffset.toNat ≤ j.leftExtent.toNat := by omega
    have right : j.rightOffset.toNat ≤ j.rightExtent.toNat := by omega
    rw [Libp2p.Copy.subtraction_nat _ _ left, Libp2p.Copy.subtraction_nat _ _ right]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨left, a, right, b⟩
    rw [Libp2p.Copy.subtraction_nat _ _ (by omega)] at a
    rw [Libp2p.Copy.subtraction_nat _ _ (by omega)] at b
    omega

theorem setupSites_split (j : Descriptor) :
    setupSites j = leftSites j ++ (if leftOffsetBad j ∨ leftCountBad j then [] else rightSites j) := by
  by_cases a : leftOffsetBad j <;> by_cases b : leftCountBad j <;>
    by_cases c : rightOffsetBad j <;> by_cases d : rightCountBad j <;>
      simp_all [setupSites, leftSites, rightSites]


set_option maxHeartbeats 3000000 in
theorem prepareLeft {p : Placement} {base job left right : Address} {s : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : s.regs.get? .PC = some (sitePC base 0)) (arg : GPR.descriptor.get s = some job)
    (leftReg : GPR.source.get s = some left) (rightReg : GPR.dest.get s = some right)
    (reads : DescriptorReads inputs job) :
    let j := readJob p s job
    ∃ t, LocalLog p base inputs output (leftSites j) ((leftSites j).map (setupEvent base job)) s t ∧
      Frame p output s t ∧ t.mem = s.mem ∧
      GPR.descriptor.get t = some job ∧ GPR.dest.get t = some right ∧
      (if leftOffsetBad j ∨ leftCountBad j then t.regs.get? .PC = some (sitePC base 32)
       else t.regs.get? .PC = some (sitePC base 7) ∧ GPR.source.get t = some (left + j.leftOffset) ∧
         GPR.sourceOffset.get t = some j.count) := by
  let j := readJob p s job
  change ∃ t, LocalLog p base inputs output (leftSites j) ((leftSites j).map (setupEvent base job)) s t ∧
    Frame p output s t ∧ t.mem = s.mem ∧ GPR.descriptor.get t = some job ∧ GPR.dest.get t = some right ∧
    (if leftOffsetBad j ∨ leftCountBad j then t.regs.get? .PC = some (sitePC base 32)
     else t.regs.get? .PC = some (sitePC base 7) ∧ GPR.source.get t = some (left + j.leftOffset) ∧
       GPR.sourceOffset.get t = some j.count)
  let a := linearState base 0 .count j.leftExtent s
  let b := linearState base 1 .destOffset j.leftOffset a
  obtain ⟨loadA, frameA⟩ := (Frame.refl p output s).descriptorStep boundary code pc
    (dst := .count) .leftExtent arg reads (by simp) rfl rfl
  have pcA : a.regs.get? .PC = some (sitePC base 1) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have argA : GPR.descriptor.get a = some job := (linearOther (by decide) ..).trans arg
  obtain ⟨loadB, frameB⟩ := frameA.descriptorStep boundary code pcA
    (dst := .destOffset) .leftOffset argA reads (by simp) rfl rfl
  have pcB : b.regs.get? .PC = some (sitePC base 2) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have extentB : GPR.count.get b = some j.leftExtent := by
    rw [linearOther (by decide : GPR.count ≠ .destOffset)]; exact linearGet ..
  have offsetB : GPR.destOffset.get b = some j.leftOffset := linearGet ..
  have getB {r : GPR} (x : r ≠ .count) (y : r ≠ .destOffset) : r.get b = r.get s := by
    rw [linearOther y, linearOther x]
  let c := testedState base 2 32 (decide (leftOffsetBad j)) b
  obtain ⟨guard, frameC⟩ := frameB.branchCompare boundary code pcB
    (left := .count) (right := .destOffset) .leftOffset extentB offsetB
  have checked : LocalAt p base inputs output 2 b c := guard
  have frontOffset := loadA.append (loadB.append (LocalLog.single checked (show accessAt b 2 = [] from rfl)))
  have pcC : c.regs.get? .PC = some (sitePC base (if decide (leftOffsetBad j) then 32 else 3)) :=
    testedPC (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have getC (r : GPR) : r.get c = r.get b := testedRegisters r
  have memC : c.mem = s.mem := testedMemory
  by_cases badOffset : leftOffsetBad j
  · refine ⟨c, ?_, frameC, memC, (getC _).trans ((getB (by decide) (by decide)).trans arg),
      (getC _).trans ((getB (by decide) (by decide)).trans rightReg), ?_⟩
    · simpa only [leftSites, if_pos badOffset] using frontOffset
    · simpa [badOffset] using pcC
  · have pcC' : c.regs.get? .PC = some (sitePC base 3) := by simpa [badOffset] using pcC
    let capacity := j.leftExtent - j.leftOffset
    let d := linearState base 3 .count capacity c
    obtain ⟨subtract, frameD⟩ := frameC.binary boundary code pcC'
      (left := .count) (right := .destOffset) (dst := .count) .leftCapacity
      ((getC _).trans extentB) ((getC _).trans offsetB) rfl
    have getD {r : GPR} (apart : r ≠ .count) : r.get d = r.get b :=
      (linearOther apart ..).trans (getC _)
    have argD := (getD (r := .descriptor) (by decide)).trans ((getB (by decide) (by decide)).trans arg)
    let e := linearState base 4 .sourceOffset j.count d
    have pcD : d.regs.get? .PC = some (sitePC base 4) := linearPC
      (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
    obtain ⟨loadCount, frameE⟩ := frameD.descriptorStep boundary code pcD
      (dst := .sourceOffset) .count argD reads (by simp) rfl memC
    have pcE : e.regs.get? .PC = some (sitePC base 5) := linearPC
      (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
    have capE : GPR.count.get e = some capacity := by
      rw [linearOther (by decide : GPR.count ≠ .sourceOffset)]; exact linearGet ..
    have countE : GPR.sourceOffset.get e = some j.count := linearGet ..
    let f := testedState base 5 32 (decide (leftCountBad j)) e
    obtain ⟨guardCount, frameF⟩ := frameE.branchCompare boundary code pcE
      (left := .count) (right := .sourceOffset) .leftCount capE countE
    have checkedCount : LocalAt p base inputs output 5 e f := guardCount
    have front := frontOffset.append ((LocalLog.single subtract (show accessAt c 3 = [] from rfl)).append
      (loadCount.append (LocalLog.single checkedCount (show accessAt e 5 = [] from rfl))))
    have pcF : f.regs.get? .PC = some (sitePC base (if decide (leftCountBad j) then 32 else 6)) :=
      testedPC (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
    have getF (r : GPR) : r.get f = r.get e := testedRegisters r
    have unchanged {r : GPR} (x : r ≠ .count) (y : r ≠ .destOffset) (z : r ≠ .sourceOffset) :
        r.get f = r.get s :=
      (getF _).trans ((linearOther z ..).trans ((getD x).trans (getB x y)))
    have argF := (unchanged (r := .descriptor) (by decide) (by decide) (by decide)).trans arg
    have rightF := (unchanged (r := .dest) (by decide) (by decide) (by decide)).trans rightReg
    have memF : f.mem = s.mem := testedMemory.trans memC
    by_cases badCount : leftCountBad j
    · refine ⟨f, ?_, frameF, memF, argF, rightF, ?_⟩
      · simpa only [leftSites, if_neg badOffset, if_pos badCount, List.append_nil] using front
      · simpa [badOffset, badCount] using pcF
    · have pcF' : f.regs.get? .PC = some (sitePC base 6) := by simpa [badCount] using pcF
      have leftF := (unchanged (r := .source) (by decide) (by decide) (by decide)).trans leftReg
      have offF : GPR.destOffset.get f = some j.leftOffset := by
        rw [getF, linearOther (by decide : GPR.destOffset ≠ .sourceOffset), getD (by decide)]
        exact offsetB
      let u := linearState base 6 .source (left + j.leftOffset) f
      obtain ⟨form, frameU⟩ := frameF.binary boundary code pcF'
        (left := .source) (right := .destOffset) (dst := .source) .leftAddress leftF offF rfl
      have pcU : u.regs.get? .PC = some (sitePC base 7) := linearPC
        (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
      refine ⟨u, ?_, frameU, memF, (linearOther (by decide) ..).trans argF,
        (linearOther (by decide) ..).trans rightF, ?_⟩
      · simpa only [leftSites, if_neg badOffset, if_neg badCount] using
          front.append (LocalLog.single form (show accessAt f 6 = [] from rfl))
      · simp only [badOffset, badCount, or_self, if_false]
        exact ⟨pcU, linearGet ..,
          (linearOther (by decide : GPR.sourceOffset ≠ .source) ..).trans ((getF _).trans countE)⟩

set_option maxHeartbeats 3000000 in
theorem prepareRight {p : Placement} {base job right leftStart : Address} {s t : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (mem : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 7)) (arg : GPR.descriptor.get t = some job)
    (leftReg : GPR.source.get t = some leftStart) (rightReg : GPR.dest.get t = some right)
    (countReg : GPR.sourceOffset.get t = some (readJob p s job).count)
    (reads : DescriptorReads inputs job) :
    let j := readJob p s job
    ∃ u, LocalLog p base inputs output (rightSites j) ((rightSites j).map (setupEvent base job)) t u ∧
      Frame p output s u ∧ u.mem = s.mem ∧
      (if rightOffsetBad j ∨ rightCountBad j then u.regs.get? .PC = some (sitePC base 32)
       else u.regs.get? .PC = some (sitePC base 16) ∧ GPR.source.get u = some leftStart ∧
         GPR.dest.get u = some (right + j.rightOffset) ∧ GPR.sourceOffset.get u = some j.count ∧
         GPR.mode.get u = some 0) := by
  let j := readJob p s job
  change ∃ u, LocalLog p base inputs output (rightSites j) ((rightSites j).map (setupEvent base job)) t u ∧
    Frame p output s u ∧ u.mem = s.mem ∧
    (if rightOffsetBad j ∨ rightCountBad j then u.regs.get? .PC = some (sitePC base 32)
     else u.regs.get? .PC = some (sitePC base 16) ∧ GPR.source.get u = some leftStart ∧
       GPR.dest.get u = some (right + j.rightOffset) ∧ GPR.sourceOffset.get u = some j.count ∧
       GPR.mode.get u = some 0)
  let a := linearState base 7 .count j.rightExtent t
  let b := linearState base 8 .destOffset j.rightOffset a
  obtain ⟨loadA, frameA⟩ := frame.descriptorStep boundary code pc
    (dst := .count) .rightExtent arg reads (by simp) rfl mem
  have pcA : a.regs.get? .PC = some (sitePC base 8) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have argA : GPR.descriptor.get a = some job := (linearOther (by decide) ..).trans arg
  obtain ⟨loadB, frameB⟩ := frameA.descriptorStep boundary code pcA
    (dst := .destOffset) .rightOffset argA reads (by simp) rfl mem
  have pcB : b.regs.get? .PC = some (sitePC base 9) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have extentB : GPR.count.get b = some j.rightExtent := by
    rw [linearOther (by decide : GPR.count ≠ .destOffset)]; exact linearGet ..
  have offsetB : GPR.destOffset.get b = some j.rightOffset := linearGet ..
  have getB {r : GPR} (x : r ≠ .count) (y : r ≠ .destOffset) : r.get b = r.get t := by
    rw [linearOther y, linearOther x]
  let c := testedState base 9 32 (decide (rightOffsetBad j)) b
  obtain ⟨guard, frameC⟩ := frameB.branchCompare boundary code pcB
    (left := .count) (right := .destOffset) .rightOffset extentB offsetB
  have checked : LocalAt p base inputs output 9 b c := guard
  have frontOffset := loadA.append (loadB.append (LocalLog.single checked (show accessAt b 9 = [] from rfl)))
  have pcC : c.regs.get? .PC = some (sitePC base (if decide (rightOffsetBad j) then 32 else 10)) :=
    testedPC (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have getC (r : GPR) : r.get c = r.get b := testedRegisters r
  have memC : c.mem = s.mem := testedMemory.trans mem
  by_cases badOffset : rightOffsetBad j
  · refine ⟨c, ?_, frameC, memC, ?_⟩
    · simpa only [rightSites, if_pos badOffset] using frontOffset
    · simpa [badOffset] using pcC
  · have pcC' : c.regs.get? .PC = some (sitePC base 10) := by simpa [badOffset] using pcC
    let capacity := j.rightExtent - j.rightOffset
    let d := linearState base 10 .count capacity c
    obtain ⟨subtract, frameD⟩ := frameC.binary boundary code pcC'
      (left := .count) (right := .destOffset) (dst := .count) .rightCapacity
      ((getC _).trans extentB) ((getC _).trans offsetB) rfl
    have getD {r : GPR} (apart : r ≠ .count) : r.get d = r.get b :=
      (linearOther apart ..).trans (getC _)
    have pcD : d.regs.get? .PC = some (sitePC base 11) := linearPC
      (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
    have countD : GPR.sourceOffset.get d = some j.count :=
      (getD (by decide)).trans ((getB (by decide) (by decide)).trans countReg)
    let e := testedState base 11 32 (decide (rightCountBad j)) d
    obtain ⟨guardCount, frameE⟩ := frameD.branchCompare boundary code pcD
      (left := .count) (right := .sourceOffset) .rightCount (linearGet ..) countD
    have checkedCount : LocalAt p base inputs output 11 d e := guardCount
    have front := frontOffset.append ((LocalLog.single subtract (show accessAt c 10 = [] from rfl)).append
      (LocalLog.single checkedCount (show accessAt d 11 = [] from rfl)))
    have pcE : e.regs.get? .PC = some (sitePC base (if decide (rightCountBad j) then 32 else 12)) :=
      testedPC (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
    have getE (r : GPR) : r.get e = r.get d := testedRegisters r
    have unchanged {r : GPR} (x : r ≠ .count) (y : r ≠ .destOffset) : r.get e = r.get t :=
      (getE _).trans ((getD x).trans (getB x y))
    have memE : e.mem = s.mem := testedMemory.trans memC
    by_cases badCount : rightCountBad j
    · refine ⟨e, ?_, frameE, memE, ?_⟩
      · simpa only [rightSites, if_neg badOffset, if_pos badCount, List.append_nil] using front
      · simpa [badOffset, badCount] using pcE
    · have pcE' : e.regs.get? .PC = some (sitePC base 12) := by simpa [badCount] using pcE
      have rightE := (unchanged (r := .dest) (by decide) (by decide)).trans rightReg
      have offE : GPR.destOffset.get e = some j.rightOffset := by
        rw [getE, getD (by decide)]
        exact offsetB
      let f := linearState base 12 .dest (right + j.rightOffset) e
      obtain ⟨form, frameF⟩ := frameE.binary boundary code pcE'
        (left := .dest) (right := .destOffset) (dst := .dest) .rightAddress rightE offE rfl
      have pcF : f.regs.get? .PC = some (sitePC base 13) := linearPC
        (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
      let g := linearState base 13 .count 0 f
      obtain ⟨clearG, frameG⟩ := frameF.literal boundary code pcF (dst := .count) .initLeft rfl
      have pcG : g.regs.get? .PC = some (sitePC base 14) := linearPC
        (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
      let h := linearState base 14 .destOffset 0 g
      obtain ⟨clearH, frameH⟩ := frameG.literal boundary code pcG (dst := .destOffset) .initRight rfl
      have pcH : h.regs.get? .PC = some (sitePC base 15) := linearPC
        (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
      let u := linearState base 15 .mode 0 h
      obtain ⟨clearU, frameU⟩ := frameH.literal boundary code pcH (dst := .mode) .initDifference rfl
      have pcU : u.regs.get? .PC = some (sitePC base 16) := linearPC
        (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
      have keep {r : GPR} (x : r ≠ .mode) (y : r ≠ .destOffset) (z : r ≠ .count) : r.get u = r.get f := by
        rw [linearOther x, linearOther y, linearOther z]
      refine ⟨u, ?_, frameU, memE, ?_⟩
      · simpa only [rightSites, if_neg badOffset, if_neg badCount] using
          front.append ((LocalLog.single form (show accessAt e 12 = [] from rfl)).append
            ((LocalLog.single clearG (show accessAt f 13 = [] from rfl)).append
            ((LocalLog.single clearH (show accessAt g 14 = [] from rfl)).append
              (LocalLog.single clearU (show accessAt h 15 = [] from rfl)))))
      · simp only [badOffset, badCount, or_self, if_false]
        exact ⟨pcU, (keep (by decide) (by decide) (by decide)).trans
          ((linearOther (by decide : GPR.source ≠ .dest) ..).trans
          ((unchanged (by decide) (by decide)).trans leftReg)),
          (keep (by decide) (by decide) (by decide)).trans (linearGet ..),
          (keep (by decide) (by decide) (by decide)).trans
          ((linearOther (by decide : GPR.sourceOffset ≠ .dest) ..).trans ((getE _).trans countD)),
          linearGet ..⟩

end Libp2p.ByteEquality.RISCV64
