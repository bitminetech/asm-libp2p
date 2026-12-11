import Models.ByteEqualityARM64Contract
import Proofs.ByteEqualityARM64Guards

namespace Libp2p.ByteEquality.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)

def checked (base : Address) (s : State) (rhs : Reg) (ok : Site) : State :=
  (s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 rhs))).setPC
    (if (s.readReg64 .x4).toNat < (s.readReg64 rhs).toNat then pcAt base 34 else pcAt base ok)

theorem checkedRun {cmp branch : Site} {rhs : Reg} {disp : Address} {base : Address} {s : State}
    (kind : Guard cmp branch rhs disp) (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt base cmp) :
    Run base [cmp, branch] [(pcAt base cmp, []), (pcAt base branch, [])] s
      (checked base s rhs (branch + 1)) := runGuard kind image live pc

def leftSites (j : Descriptor) : List Site :=
  [0, 1, 2] ++ if leftOffsetBad j then [] else [3, 4, 5, 6]

def rightSites (j : Descriptor) : List Site :=
  [7, 8, 9, 10] ++ if rightOffsetBad j then [] else
    [11, 12, 13] ++ if rightCountBad j then [] else [14, 15, 16, 17]

theorem prepareLeft {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = pcAt base 0)
    (reads : jobReadable s) :
    let j := descriptor s
    ∃ t, Run base (leftSites j) ((leftSites j).map (setupEvent base (s.readReg64 .x0))) s t ∧
      t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
      t.readReg64 .x2 = s.readReg64 .x2 ∧ t.readReg64 .x3 = s.readReg64 .x3 ∧
      t.readReg64 .lr = s.readReg64 .lr ∧
      (if leftOffsetBad j ∨ leftCountBad j then t.pc = pcAt base 34 else
        t.pc = pcAt base 7 ∧ t.readReg64 x5 = j.leftOffset ∧ t.readReg64 x6 = j.count) := by
  let j := descriptor s
  let u := ((s.writeReg64 .x4 j.leftExtent).writeReg64 x5 j.leftOffset).advancePC
  have a : Run base [0] [setupEvent base (s.readReg64 .x0) 0] s u := by
    have first : s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true := by
      rw [BitVec.add_zero]; exact reads.1
    have second : s.mem.canRead (s.readReg64 .x0 + 0#64 + 8#64) 8 = true := by
      rw [BitVec.add_zero]; exact reads.2.1
    have effect := loadPair .left base s first second
    change (program base).evalInst instructions[0]! s =
      ((s.writeReg64 .x4 (s.mem.read64 (s.readReg64 .x0 + 0#64))).writeReg64 x5
        (s.mem.read64 (s.readReg64 .x0 + 0#64 + 8#64))).advancePC at effect
    rw [BitVec.add_zero] at effect
    have loaded : Run base [0] [(s.pc, accessAt s 0)] s u := single 0 image live pc effect
    have events : (s.pc, accessAt s 0) = setupEvent base (s.readReg64 .x0) 0 := by
      rw [pc]
      change (pcAt base 0, [(⟨s.readReg64 .x0 + 0#64, 8, false⟩ : DataAccess),
        ⟨s.readReg64 .x0 + 0#64 + 8#64, 8, false⟩]) = _
      rw [BitVec.add_zero]
      rfl
    simpa only [events] using loaded
  have pcU : u.pc = pcAt base 1 := by
    change s.pc + 4 = _
    rw [pc]; simp only [pcAt, BitVec.add_assoc]; rfl
  let v := checked base u x5 3
  have b : Run base [1, 2] ([(1 : Site), 2].map (setupEvent base (s.readReg64 .x0))) u v :=
    checkedRun .leftOffset (s := u) image live pcU
  have pcV : v.pc = if leftOffsetBad j then pcAt base 34 else pcAt base 3 := rfl
  dsimp only
  simp only [show descriptor s = j by rfl]
  by_cases bad : leftOffsetBad j
  · refine ⟨v, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · simpa only [leftSites, if_pos bad, List.append_nil] using a.trans b
    · simpa only [bad, true_or, if_true] using pcV
  · rw [if_neg bad] at pcV
    let w := (v.writeReg64 .x4 (j.leftExtent - j.leftOffset)).advancePC
    have c : Run base [3] [setupEvent base (s.readReg64 .x0) 3] v w := by
      have got := single 3 (s := v) image live pcV (reduceExtent .left base v)
      simpa only [pcV, accessAt, setupEvent, instructions] using got
    have pcW : w.pc = pcAt base 4 := by
      change v.pc + 4 = _
      rw [pcV]; simp only [pcAt, BitVec.add_assoc]; rfl
    let x := (w.writeReg64 x6 j.count).advancePC
    have d : Run base [4] [setupEvent base (s.readReg64 .x0) 4] w x := by
      have got := single 4 (s := w) image live pcW (loadCount base w reads.2.2.2.2)
      simpa only [pcW, accessAt, setupEvent, instructions] using got
    have pcX : x.pc = pcAt base 5 := by
      change w.pc + 4 = _
      rw [pcW]; simp only [pcAt, BitVec.add_assoc]; rfl
    let y := checked base x x6 7
    have e : Run base [5, 6] ([(5 : Site), 6].map (setupEvent base (s.readReg64 .x0))) x y :=
      checkedRun .leftCount (s := x) image live pcX
    have pcY : y.pc = if leftCountBad j then pcAt base 34 else pcAt base 7 := rfl
    refine ⟨y, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · simpa only [leftSites, if_neg bad] using a.trans (b.trans (c.trans (d.trans e)))
    · by_cases short : leftCountBad j
      · simpa only [bad, short, false_or, if_true] using pcY
      · simp only [bad, short, false_or, if_false]
        exact ⟨by simpa only [if_neg short] using pcY, rfl, rfl⟩

inductive ClearSite : Site → Reg → Prop where
  | accumulator : ClearSite 15 x7
  | left : ClearSite 16 x8
  | right : ClearSite 17 x9
  | finalAccumulator : ClearSite 28 x7
  | finalLeft : ClearSite 29 x8
  | finalRight : ClearSite 30 x9
  | status : ClearSite 32 .x0

set_option linter.unusedSimpArgs false in
theorem clearReg {site : Site} {reg : Reg} (kind : ClearSite site reg) (base : Address) (s : State) :
    (program base).evalInst instructions[site.val]! s = (s.writeReg64 reg 0).advancePC := by
  have op : instructions[site.val]! = clear reg := by cases kind <;> rfl
  rw [op]
  simp [clear, Program.evalInst, execInstWithSvc, execLogicalShift, shiftVal, shift64,
    evalLogical, State.readReg, State.readReg64, State.writeReg]

set_option maxHeartbeats 1800000 in
theorem prepareRight {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = pcAt base 7)
    (reads : jobReadable s) (matched : s.readReg64 x6 = (descriptor s).count) :
    let j := descriptor s
    ∃ t, Run base (rightSites j) ((rightSites j).map (setupEvent base (s.readReg64 .x0))) s t ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 .x3 = s.readReg64 .x3 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      (if rightOffsetBad j ∨ rightCountBad j then t.pc = pcAt base 34 else
        t.pc = pcAt base 18 ∧ t.readReg64 .x1 = s.readReg64 .x1 + s.readReg64 x5 ∧
        t.readReg64 .x2 = s.readReg64 .x2 + j.rightOffset ∧
        t.readReg64 x6 = s.readReg64 x6 ∧ t.readReg64 x7 = 0#64) := by
  let j := descriptor s
  let u := (s.writeReg64 .x1 (s.readReg64 .x1 + s.readReg64 x5)).advancePC
  have a : Run base [7] [setupEvent base (s.readReg64 .x0) 7] s u := by
    have got := single 7 image live pc (offsetPointer .left base s)
    simpa only [pc, accessAt, setupEvent, instructions] using got
  have pcU : u.pc = pcAt base 8 := by
    change s.pc + 4 = _
    rw [pc]; simp only [pcAt, BitVec.add_assoc]; rfl
  let v := ((u.writeReg64 .x4 j.rightExtent).writeReg64 x5 j.rightOffset).advancePC
  have b : Run base [8] [setupEvent base (s.readReg64 .x0) 8] u v := by
    have second : u.mem.canRead (u.readReg64 .x0 + 16#64 + 8#64) 8 = true := by
      change s.mem.canRead (s.readReg64 .x0 + 16#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact reads.2.2.2.1
    have got := single 8 (s := u) image live pcU (loadPair .right base u reads.2.2.1 second)
    have evt : (u.pc, accessAt u 8) = setupEvent base (s.readReg64 .x0) 8 := by
      rw [pcU]
      change (pcAt base 8, [(⟨s.readReg64 .x0 + 16#64, 8, false⟩ : DataAccess),
        ⟨s.readReg64 .x0 + 16#64 + 8#64, 8, false⟩]) = _
      rw [BitVec.add_assoc]
      rfl
    change Run base [8] [(u.pc, accessAt u 8)] u
      ((u.writeReg64 .x4 (s.mem.read64 (s.readReg64 .x0 + 16#64))).writeReg64 x5
        (s.mem.read64 (s.readReg64 .x0 + 16#64 + 8#64))).advancePC at got
    rw [BitVec.add_assoc] at got
    exact evt ▸ got
  have pcV : v.pc = pcAt base 9 := by
    change u.pc + 4 = _
    rw [pcU]; simp only [pcAt, BitVec.add_assoc]; rfl
  let w := checked base v x5 11
  have c : Run base [9, 10] ([(9 : Site), 10].map (setupEvent base (s.readReg64 .x0))) v w :=
    checkedRun .rightOffset (s := v) image live pcV
  have pcW : w.pc = if rightOffsetBad j then pcAt base 34 else pcAt base 11 := rfl
  dsimp only
  simp only [show descriptor s = j by rfl]
  by_cases bad : rightOffsetBad j
  · refine ⟨w, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · simpa only [rightSites, if_pos bad, List.append_nil] using a.trans (b.trans c)
    · simpa only [bad, true_or, if_true] using pcW
  · rw [if_neg bad] at pcW
    let x := (w.writeReg64 .x4 (j.rightExtent - j.rightOffset)).advancePC
    have d : Run base [11] [setupEvent base (s.readReg64 .x0) 11] w x := by
      have got := single 11 (s := w) image live pcW (reduceExtent .right base w)
      simpa only [pcW, accessAt, setupEvent, instructions] using got
    have pcX : x.pc = pcAt base 12 := by
      change w.pc + 4 = _
      rw [pcW]; simp only [pcAt, BitVec.add_assoc]; rfl
    let y := checked base x x6 14
    have e : Run base [12, 13] ([(12 : Site), 13].map (setupEvent base (s.readReg64 .x0))) x y :=
      checkedRun .rightCount (s := x) image live pcX
    have pcY : y.pc = if (j.rightExtent - j.rightOffset).toNat < (s.readReg64 x6).toNat
        then pcAt base 34 else pcAt base 14 := rfl
    by_cases short : (j.rightExtent - j.rightOffset).toNat < (s.readReg64 x6).toNat
    · have label : y.pc = pcAt base 34 := by rw [pcY, if_pos short]
      have shortJob : rightCountBad j := by
        unfold rightCountBad
        rwa [← matched]
      refine ⟨y, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · simpa only [rightSites, if_neg bad, if_pos shortJob, List.append_nil] using
          a.trans (b.trans (c.trans (d.trans e)))
      · simpa only [bad, shortJob, false_or, if_true] using label
    · have label : y.pc = pcAt base 14 := by rw [pcY, if_neg short]
      let z := (y.writeReg64 .x2 (s.readReg64 .x2 + j.rightOffset)).advancePC
      have f : Run base [14] [setupEvent base (s.readReg64 .x0) 14] y z := by
        have got := single 14 (s := y) image live label (offsetPointer .right base y)
        simpa only [label, accessAt, setupEvent, instructions] using got
      have pcZ : z.pc = pcAt base 15 := by
        change y.pc + 4 = _
        rw [label]; simp only [pcAt, BitVec.add_assoc]; rfl
      let q := (z.writeReg64 x7 0).advancePC
      have g : Run base [15] [setupEvent base (s.readReg64 .x0) 15] z q := by
        have got := single 15 (s := z) image live pcZ (clearReg .accumulator base z)
        simpa only [pcZ, accessAt, setupEvent, instructions, clear] using got
      have pcQ : q.pc = pcAt base 16 := by
        change z.pc + 4 = _
        rw [pcZ]; simp only [pcAt, BitVec.add_assoc]; rfl
      let r := (q.writeReg64 x8 0).advancePC
      have h : Run base [16] [setupEvent base (s.readReg64 .x0) 16] q r := by
        have got := single 16 (s := q) image live pcQ (clearReg .left base q)
        simpa only [pcQ, accessAt, setupEvent, instructions, clear] using got
      have pcR : r.pc = pcAt base 17 := by
        change q.pc + 4 = _
        rw [pcQ]; simp only [pcAt, BitVec.add_assoc]; rfl
      let t := (r.writeReg64 x9 0).advancePC
      have i : Run base [17] [setupEvent base (s.readReg64 .x0) 17] r t := by
        have got := single 17 (s := r) image live pcR (clearReg .right base r)
        simpa only [pcR, accessAt, setupEvent, instructions, clear] using got
      have pcT : t.pc = pcAt base 18 := by
        change r.pc + 4 = _
        rw [pcR]; simp only [pcAt, BitVec.add_assoc]; rfl
      have noShort : ¬ rightCountBad j := by
        unfold rightCountBad
        rwa [← matched]
      refine ⟨t, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · simpa only [rightSites, if_neg bad, if_neg noShort] using
          a.trans (b.trans (c.trans (d.trans (e.trans (f.trans (g.trans (h.trans i)))))))
      · simp only [bad, noShort, false_or, if_false]
        exact ⟨pcT, rfl, rfl, rfl, rfl⟩

theorem valid_iff_guards (j : Descriptor) :
    j.toJob.Valid ↔ ¬ (leftOffsetBad j ∨ leftCountBad j ∨ rightOffsetBad j ∨ rightCountBad j) := by
  rw [valid_iff_subtract]
  change (j.leftOffset.toNat ≤ j.leftExtent.toNat ∧
      j.count.toNat ≤ j.leftExtent.toNat - j.leftOffset.toNat ∧
      j.rightOffset.toNat ≤ j.rightExtent.toNat ∧
      j.count.toNat ≤ j.rightExtent.toNat - j.rightOffset.toNat) ↔ _
  unfold leftOffsetBad leftCountBad rightOffsetBad rightCountBad
  by_cases l : j.leftExtent.toNat < j.leftOffset.toNat
  · omega
  by_cases r : j.rightExtent.toNat < j.rightOffset.toNat
  · omega
  have leftSub := Libp2p.Copy.subtraction_nat j.leftExtent j.leftOffset (by omega)
  have rightSub := Libp2p.Copy.subtraction_nat j.rightExtent j.rightOffset (by omega)
  rw [leftSub, rightSub]
  omega

set_option maxHeartbeats 1000000 in
theorem prepare {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = pcAt base 0)
    (reads : jobReadable s) :
    let j := descriptor s
    ∃ t, Run base (setupSites j) ((setupSites j).map (setupEvent base (s.readReg64 .x0))) s t ∧
      t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x3 = s.readReg64 .x3 ∧
      t.readReg64 .lr = s.readReg64 .lr ∧
      (if j.toJob.Valid then
        t.pc = pcAt base 18 ∧ t.readReg64 .x1 = s.readReg64 .x1 + j.leftOffset ∧
        t.readReg64 .x2 = s.readReg64 .x2 + j.rightOffset ∧
        t.readReg64 x6 = j.count ∧ t.readReg64 x7 = 0#64
      else t.pc = pcAt base 34) := by
  let j := descriptor s
  dsimp only
  simp only [show descriptor s = j by rfl]
  obtain ⟨u, front, memory, status, arg, left, right, out, lr, checkedLeft⟩ :=
    prepareLeft image live pc reads
  change Run base (leftSites j) ((leftSites j).map (setupEvent base (s.readReg64 .x0))) s u at front
  change (if leftOffsetBad j ∨ leftCountBad j then u.pc = pcAt base 34 else
    u.pc = pcAt base 7 ∧ u.readReg64 x5 = j.leftOffset ∧ u.readReg64 x6 = j.count) at checkedLeft
  by_cases leftBad : leftOffsetBad j ∨ leftCountBad j
  · have invalid : ¬ j.toJob.Valid := by
      intro valid
      apply (valid_iff_guards j).mp valid
      exact leftBad.elim Or.inl (fun h => Or.inr (Or.inl h))
    refine ⟨u, ?_, memory, status, arg, out, lr, ?_⟩
    · rcases leftBad with offset | count
      · simpa only [leftSites, setupSites, if_pos offset, List.append_nil] using front
      · by_cases offset : leftOffsetBad j
        · simpa only [leftSites, setupSites, if_pos offset, List.append_nil] using front
        · simpa only [leftSites, setupSites, if_neg offset, if_pos count, List.append_nil] using front
    · simpa only [if_neg invalid, if_pos leftBad] using checkedLeft
  · rw [if_neg leftBad] at checkedLeft
    obtain ⟨atRight, offset, count⟩ := checkedLeft
    have sameJob : descriptor u = j := by
      change descriptor u = descriptor s
      unfold descriptor
      rw [memory, arg]
    have readsU : jobReadable u := by unfold jobReadable; rw [memory, arg]; exact reads
    obtain ⟨t, back, mem, alive, job, result, link, checkedRight⟩ :=
      prepareRight (memory ▸ image) (status.trans live) atRight readsU (sameJob.symm ▸ count)
    rw [sameJob, arg] at back
    rw [sameJob] at checkedRight
    have joinedTrace : setupSites j = leftSites j ++ rightSites j := by
      have lo : ¬ leftOffsetBad j := fun h => leftBad (.inl h)
      have lc : ¬ leftCountBad j := fun h => leftBad (.inr h)
      simp [setupSites, leftSites, if_neg lo, if_neg lc, rightSites]
    refine ⟨t, ?_, mem.trans memory, alive.trans status, job.trans arg, result.trans out,
      link.trans lr, ?_⟩
    · rw [joinedTrace, List.map_append]
      exact front.trans back
    · by_cases bad : rightOffsetBad j ∨ rightCountBad j
      · have invalid : ¬ j.toJob.Valid := by
          intro valid
          exact (valid_iff_guards j).mp valid (Or.inr (Or.inr bad))
        simpa only [if_neg invalid, if_pos bad] using checkedRight
      · have valid : j.toJob.Valid := by
          apply (valid_iff_guards j).mpr
          rintro (a | b | rightBad)
          · exact leftBad (Or.inl a)
          · exact leftBad (Or.inr b)
          · exact bad rightBad
        rw [if_neg bad] at checkedRight
        rw [if_pos valid]
        obtain ⟨atLoop, lp, rp, n, acc⟩ := checkedRight
        exact ⟨atLoop, by rw [lp, left, offset], by rw [rp, right], n.trans count, acc⟩

end Libp2p.ByteEquality.ARM64
