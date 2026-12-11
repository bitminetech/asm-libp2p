import Proofs.CopyARM64Validate

namespace Libp2p.Copy.ARM64

open Arm64

def descriptorWord (s : State) (offset : Word) : Word :=
  s.mem.read64 (s.readReg64 .x0 + offset)

def readJob (s : State) : WordJob :=
  ⟨descriptorWord s 0, descriptorWord s 8, descriptorWord s 16,
    descriptorWord s 24, descriptorWord s 32, descriptorWord s 40⟩

abbrev checkRange (offset count extent : Word) : Prop :=
  extent.toNat < offset.toNat ∨ extent.toNat - offset.toNat < count.toNat

def rangeLen (offset extent : Word) : Nat := if extent.toNat < offset.toNat then 2 else 5

def validationSites (job : WordJob) : List Site :=
  [0, 1, 2] ++
  ([3, 4, 5, 6, 7] : List Site).take (rangeLen job.destinationOffset job.stateExtent) ++
  if checkRange job.destinationOffset job.count job.stateExtent then []
  else
    [8, 9, 10] ++ routeSites job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count ++
    if modeInvalid job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count then []
    else
      let extent := if job.mode = 0 then job.sourceExtent else job.stateExtent
      ([22, 23, 24, 25, 26] : List Site).take (rangeLen job.sourceOffset extent) ++
      if checkRange job.sourceOffset job.count extent then [] else [27, 28]

def jobReadOffset (site : Site) : Option Word :=
  if site = 0 then some 40
  else if site = 1 then some 32
  else if site = 2 then some 16
  else if site = 8 then some 24
  else if site = 9 then some 8
  else if site = 10 then some 0
  else if site = 21 then some 16
  else none

def validationEvents (base job : Word) (descriptor : WordJob) : List Event :=
  (validationSites descriptor).map fun site =>
    (sitePC base site, (jobReadOffset site).toList.map fun offset => ⟨job + offset, 8, false⟩)

def planStatusSite (plan : Nat × Option (Word × Word × Word)) : Site :=
  if plan.1 = 2 then 44 else if plan.1 = 1 then 42 else 29

private theorem addressRoom (offset count extent : Word) :
    machineRoom offset count extent = true ↔ ¬checkRange offset count extent := by
  unfold checkRange
  rw [machineRoom_exact]
  simp only [withinExtent, decide_eq_true_eq, not_or]
  omega

private theorem rejectsMode (job : WordJob) (nonzero : job.mode ≠ 0#64) :
    modeInvalid job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count ↔
      job.mode ≠ 1 ∨ job.sourceExtent ≠ 0 ∨
        (!machineForwardSafe job.sourceOffset job.destinationOffset job.count) = true := by
  change (job.mode ≠ 0#64 ∧ (job.mode ≠ 1 ∨ job.sourceExtent ≠ 0 ∨
      (job.sourceOffset.toNat < job.destinationOffset.toNat ∧
        job.destinationOffset.toNat - job.sourceOffset.toNat < job.count.toNat))) ↔ _
  rw [machineForwardSafe_exact]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, ForwardSafe, not_or, Nat.not_le]
  have gap :
      ((job.sourceOffset.toNat < job.destinationOffset.toNat) ∧
        (job.destinationOffset.toNat - job.sourceOffset.toNat < job.count.toNat)) ↔
      ((job.sourceOffset.toNat < job.destinationOffset.toNat) ∧
        (job.destinationOffset.toNat < job.sourceOffset.toNat + job.count.toNat)) := by omega
  rw [gap]
  exact ⟨And.right, fun h => ⟨nonzero, h⟩⟩

set_option maxHeartbeats 3000000 in
theorem validationPlan {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base 0) (allowed : readableDescriptor s) :
    let job := readJob s
    let plan := wordPlan job (s.readReg64 .x1) (s.readReg64 .x2)
    ∃ t, Observed base (validationEvents base (s.readReg64 .x0) job) s t ∧
      t.pc = sitePC base (planStatusSite plan) ∧ t.mem = s.mem ∧ t.status = s.status ∧
      (∀ source destination count, plan.2 = some (source, destination, count) →
        t.readReg64 .x1 = source ∧ t.readReg64 .x2 = destination ∧ t.readReg64 .x3 = count) := by
  let job := readJob s
  obtain ⟨a, inputs, apc, amem, alive, ax0, ax1, ax2, ax3, ax4, ax7⟩ :=
    descriptorFront image live entry allowed
  have imgA : ImageLoaded base a.mem := amem ▸ image
  obtain ⟨b, dstRange, bpc, bmem, blive, bx0, bx1, bx2, bx3, bx4, _⟩ :=
    rangeGuard .destination imgA (alive.trans live) apc
  have countA : a.readReg64 .x3 = job.count := ax3
  have destA : a.readReg64 .x4 = job.destinationOffset := ax4
  have stateA : a.readReg64 .x7 = job.stateExtent := ax7
  rw [countA, destA, stateA] at bpc
  rw [destA, stateA] at dstRange
  by_cases shortDst : checkRange job.destinationOffset job.count job.stateExtent
  · have failRoom : machineRoom job.destinationOffset job.count job.stateExtent = false :=
      Bool.eq_false_iff.mpr fun h => (addressRoom _ _ _).mp h shortDst
    have r := inputs.trans dstRange
    have trace := r
    have pcB : b.pc = sitePC base 42 := by simpa only [if_pos shortDst] using bpc
    dsimp only
    refine ⟨b, ?_, ?_, bmem.trans amem, blive.trans alive, ?_⟩
    · change Observed base (validationEvents base (s.readReg64 .x0) job) s b
      unfold validationEvents validationSites
      rw [if_pos shortDst]
      by_cases off : job.stateExtent.toNat < job.destinationOffset.toNat
      · simp only [rangeLen, if_pos off] at trace ⊢
        exact trace
      · simp only [rangeLen, if_neg off] at trace ⊢
        exact trace
    · change b.pc = sitePC base (planStatusSite (wordPlan job _ _))
      simp only [wordPlan, failRoom, Bool.not_false, if_true, planStatusSite]
      exact pcB
    · change ∀ source destination count, (wordPlan job _ _).2 = _ → _
      simp [wordPlan, failRoom]
  · have dstRoom := (addressRoom _ _ _).mpr shortDst
    have pcB : b.pc = sitePC base 8 := by simpa only [if_neg shortDst] using bpc
    have memB := bmem.trans amem
    have liveB := blive.trans (alive.trans live)
    have jobB := bx0.trans ax0
    have descB : readableDescriptor b := by
      intro slot
      rw [memB, jobB]
      exact allowed slot
    obtain ⟨c, modeRead, cpc, cmem, clive, cx0, cx1, cx2, cx3, cx4, cx5, cx7, cx6⟩ :=
      descriptorMode (memB ▸ image) liveB pcB descB
    have memC := cmem.trans memB
    have liveC := clive.trans liveB
    have jobC := cx0.trans jobB
    have descC : readableDescriptor c := by
      intro slot
      rw [memC, jobC]
      exact allowed slot
    have getB (off : Word) : descriptorWord b off = descriptorWord s off := by
      simp only [descriptorWord, memB, jobB]
    have modeC : c.readReg64 .x6 = job.mode := cx6.trans (getB 0)
    have extentC : c.readReg64 .x7 = job.sourceExtent := cx7.trans (getB 8)
    have dstC : c.readReg64 .x4 = job.destinationOffset := cx4.trans (bx4.trans ax4)
    have srcC : c.readReg64 .x5 = job.sourceOffset := cx5.trans (getB 24)
    have countC : c.readReg64 .x3 = job.count := cx3.trans (bx3.trans ax3)
    obtain ⟨d, route, dpc, dmem, dlive, dx0, dx2, dx3, dx4, dx5, routed⟩ :=
      routeDescriptor (memC ▸ image) liveC cpc descC
    rw [jobB] at modeRead
    rw [modeC, extentC, dstC, srcC, countC, jobC] at route
    rw [modeC, extentC, dstC, srcC, countC] at dpc routed
    rw [memC, jobC] at routed
    have prefixTrace := inputs.trans (dstRange.trans (modeRead.trans route))
    have start : c.readReg64 .x1 = s.readReg64 .x1 := cx1.trans (bx1.trans ax1)
    have state : c.readReg64 .x2 = s.readReg64 .x2 := cx2.trans (bx2.trans ax2)
    have badIf (bad : modeInvalid job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count) :
        wordPlan job (s.readReg64 .x1) (s.readReg64 .x2) = (2, none) := by
      have denied := (rejectsMode job bad.1).mp bad
      simp only [wordPlan, dstRoom, Bool.not_true, Bool.false_eq_true, if_false,
        if_neg bad.1, if_pos denied]
    have memD := dmem.trans memC
    have liveD := dlive.trans liveC
    have prefixShape :
        (validationEvents base (s.readReg64 .x0) job) =
          ((([0, 1, 2] : List Site) ++
            (([3, 4, 5, 6, 7] : List Site).take (rangeLen job.destinationOffset job.stateExtent)) ++
            [8, 9, 10] ++ routeSites job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count)
            ++
            if modeInvalid job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count then []
            else
              let extent := if job.mode = 0 then job.sourceExtent else job.stateExtent
              (([22, 23, 24, 25, 26] : List Site).take (rangeLen job.sourceOffset extent)) ++
              if checkRange job.sourceOffset job.count extent then [] else [27, 28]).map
            (fun site => (sitePC base site, (jobReadOffset site).toList.map
                fun offset => ⟨s.readReg64 .x0 + offset, 8, false⟩)) := by
      simp only [validationEvents, validationSites, if_neg shortDst, List.append_assoc]
    have routeMap (i : Site)
        (member : i ∈ routeSites job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count) :
        jobReadOffset i = if i = 21 then some 16 else none := by
      let all : List Site := [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      have members : i ∈ all := by
        unfold routeSites at member
        repeat' split at member
        all_goals
          simp only [all, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
          repeat' rcases member with member | member
          all_goals decide +kernel
      have offsets : ∀ j ∈ all, jobReadOffset j = if j = 21 then some 16 else none := by
        decide +kernel
      exact offsets i members
    have routeShape :
        (routeSites job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count).map
          (fun i => if i = 21 then (sitePC base i, [DataAccess.mk (s.readReg64 .x0 + 16) 8 false])
            else (sitePC base i, [])) =
        (routeSites job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count).map
          (fun i => (sitePC base i, (jobReadOffset i).toList.map fun off =>
            ⟨s.readReg64 .x0 + off, 8, false⟩)) := by
      apply List.map_congr_left
      intro i member
      rw [routeMap i member]
      split <;> rfl
    rw [routeShape] at prefixTrace
    by_cases bad : modeInvalid job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count
    · have dpc' : d.pc = sitePC base 44 := by simpa only [if_pos bad] using dpc
      dsimp only
      refine ⟨d, ?_, ?_, memD, dlive.trans (clive.trans (blive.trans alive)), ?_⟩
      · change Observed base (validationEvents base (s.readReg64 .x0) job) s d
        rw [prefixShape, if_pos bad, List.append_nil, List.map_append, List.map_append, List.map_append]
        by_cases off : job.stateExtent.toNat < job.destinationOffset.toNat
        · simp only [rangeLen, if_pos off] at prefixTrace ⊢
          simpa only [List.append_assoc] using prefixTrace
        · simp only [rangeLen, if_neg off] at prefixTrace ⊢
          simpa only [List.append_assoc] using prefixTrace
      · change d.pc = sitePC base (planStatusSite (wordPlan job _ _))
        rw [badIf bad]
        exact dpc'
      · change ∀ source destination count, (wordPlan job _ _).2 = _ → _
        simp [badIf bad]
    · have dpc' : d.pc = sitePC base 22 := by simpa only [if_neg bad] using dpc
      obtain ⟨srcReg, extentReg⟩ := routed bad
      let extent := if job.mode = 0 then job.sourceExtent else job.stateExtent
      let srcBase := if job.mode = 0 then s.readReg64 .x1 else s.readReg64 .x2
      have srcD : d.readReg64 .x1 = srcBase := by
        rw [srcReg, start, state]
      have extentD : d.readReg64 .x7 = extent := extentReg
      have countD := dx3.trans countC
      have dstD := dx4.trans dstC
      have offsetD := dx5.trans srcC
      have stateD := dx2.trans state
      obtain ⟨e, srcRange, epc, emem, elive, _, ex1, ex2, ex3, ex4, ex5⟩ :=
        rangeGuard .source (memD ▸ image) liveD dpc'
      rw [extentD, offsetD, countD] at epc
      rw [extentD, offsetD] at srcRange
      have memE := emem.trans memD
      have liveE := elive.trans liveD
      have statusE := elive.trans (dlive.trans (clive.trans (blive.trans alive)))
      have planned : wordPlan job (s.readReg64 .x1) (s.readReg64 .x2) =
          if checkRange job.sourceOffset job.count extent then (1, none)
          else (0, some (srcBase + job.sourceOffset, s.readReg64 .x2 + job.destinationOffset, job.count)) := by
        have modePath : wordPlan job (s.readReg64 .x1) (s.readReg64 .x2) =
            if machineRoom job.sourceOffset job.count extent then
              (0, some (srcBase + job.sourceOffset, s.readReg64 .x2 + job.destinationOffset, job.count))
            else (1, none) := by
          by_cases disjoint : job.mode = 0
          · simp only [wordPlan, dstRoom, Bool.not_true, Bool.false_eq_true, if_false,
              if_pos disjoint, extent, srcBase]
          · have permitted : ¬ (job.mode ≠ 1 ∨ job.sourceExtent ≠ 0 ∨
                (!machineForwardSafe job.sourceOffset job.destinationOffset job.count) = true) :=
              fun denied => bad ((rejectsMode job disjoint).mpr denied)
            simp only [wordPlan, dstRoom, Bool.not_true, Bool.false_eq_true, if_false,
              if_neg disjoint, if_neg permitted, extent, srcBase]
        rw [modePath]
        by_cases short : checkRange job.sourceOffset job.count extent
        · have denied : machineRoom job.sourceOffset job.count extent = false :=
            Bool.eq_false_iff.mpr fun h => (addressRoom _ _ _).mp h short
          simp only [denied, Bool.false_eq_true, if_false, if_pos short]
        · have granted := (addressRoom _ _ _).mpr short
          simp only [granted, if_true, if_neg short]
      have prior := prefixTrace.trans srcRange
      have shape (tail : List Site)
          (matchTail : (if checkRange job.sourceOffset job.count extent then [] else [27, 28]) = tail) :
          validationEvents base (s.readReg64 .x0) job =
            (([0, 1, 2] : List Site) ++
              (([3, 4, 5, 6, 7] : List Site).take (rangeLen job.destinationOffset job.stateExtent)) ++
              [8, 9, 10] ++ routeSites job.mode job.sourceExtent job.destinationOffset job.sourceOffset job.count ++
              (([22, 23, 24, 25, 26] : List Site).take (rangeLen job.sourceOffset extent)) ++ tail).map
              (fun site => (sitePC base site, (jobReadOffset site).toList.map fun off =>
                ⟨s.readReg64 .x0 + off, 8, false⟩)) := by
        rw [prefixShape, if_neg bad]
        change List.map _ (_ ++ (_ ++ (if checkRange job.sourceOffset job.count extent then _ else _))) = _
        rw [matchTail]
        simp only [List.append_assoc, extent]
      by_cases short : checkRange job.sourceOffset job.count extent
      · have epc' : e.pc = sitePC base 42 := by simpa only [if_pos short] using epc
        dsimp only
        refine ⟨e, ?_, ?_, memE, statusE, ?_⟩
        · change Observed base (validationEvents base (s.readReg64 .x0) job) s e
          rw [shape [] (if_pos short)]
          simp only [List.append_nil, List.map_append]
          by_cases dstShort : job.stateExtent.toNat < job.destinationOffset.toNat
          <;> by_cases srcShort : extent.toNat < job.sourceOffset.toNat
          <;> simp only [rangeLen, if_pos, dstShort, srcShort] at prior ⊢
          <;> simpa only [List.append_assoc] using prior
        · change e.pc = sitePC base (planStatusSite (wordPlan job _ _))
          rw [planned, if_pos short]
          exact epc'
        · change ∀ source destination count, (wordPlan job _ _).2 = _ → _
          simp [planned, short]
      · have epc' : e.pc = sitePC base 27 := by simpa only [if_neg short] using epc
        obtain ⟨t, formed, tpc, tmem, tlive, tx1, tx2, tx3⟩ :=
          formAddresses (memE ▸ image) liveE epc'
        have ready := prior.trans formed
        dsimp only
        refine ⟨t, ?_, ?_, tmem.trans memE, tlive.trans statusE, ?_⟩
        · change Observed base (validationEvents base (s.readReg64 .x0) job) s t
          rw [shape [27, 28] (if_neg short)]
          simp only [List.map_append]
          by_cases dstShort : job.stateExtent.toNat < job.destinationOffset.toNat
          <;> by_cases srcShort : extent.toNat < job.sourceOffset.toNat
          <;> simp only [rangeLen, if_pos, dstShort, srcShort] at ready ⊢
          <;> simpa only [List.append_assoc] using ready
        · change t.pc = sitePC base (planStatusSite (wordPlan job _ _))
          rw [planned, if_neg short]
          exact tpc
        · change ∀ source destination count, (wordPlan job _ _).2 = _ → _
          intro source destination count ok
          rw [planned, if_neg short] at ok
          change some _ = some _ at ok
          have eq := Option.some.inj ok
          simp only [Prod.mk.injEq] at eq
          obtain ⟨rfl, rfl, rfl⟩ := eq
          rw [tx1, tx2, tx3, ex1, ex2, ex3, ex4, ex5, srcD, stateD, countD, dstD, offsetD]
          exact ⟨rfl, rfl, rfl⟩

end Libp2p.Copy.ARM64
