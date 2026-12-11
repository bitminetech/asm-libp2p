import Proofs.CopyARM64Entry

namespace Libp2p.Copy.ARM64

open Arm64

def readableDescriptor (s : State) : Prop :=
  ∀ slot : Fin 6, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * slot.val)) 8 = true

private theorem nextPC (base : Word) (i : Site) (more : i.val + 1 < 46) :
    sitePC base i + 4 = sitePC base ⟨i.val + 1, more⟩ := by
  simp only [sitePC, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  rfl

private theorem nextAt {base : Word} {i j : Site} (succ : i.val + 1 = j.val) :
    sitePC base i + 4 = sitePC base j := by
  rw [nextPC base i (succ ▸ j.isLt)]
  congr

theorem descriptorFront {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running) (entry : s.pc = sitePC base 0)
    (granted : readableDescriptor s) :
    let get (offset : Word) := s.mem.read64 (s.readReg64 .x0 + offset)
    ∃ t, Observed base
      [(sitePC base 0, [⟨s.readReg64 .x0 + 40, 8, false⟩]),
       (sitePC base 1, [⟨s.readReg64 .x0 + 32, 8, false⟩]),
       (sitePC base 2, [⟨s.readReg64 .x0 + 16, 8, false⟩])] s t ∧
      t.pc = sitePC base 3 ∧ t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
      t.readReg64 .x2 = s.readReg64 .x2 ∧ t.readReg64 .x3 = get 40 ∧
      t.readReg64 .x4 = get 32 ∧ t.readReg64 .x7 = get 16 := by
  let a := (s.writeReg64 .x3 (s.mem.read64 (s.readReg64 .x0 + 40))).advancePC
  let b := (a.writeReg64 .x4 (s.mem.read64 (s.readReg64 .x0 + 32))).advancePC
  let t := (b.writeReg64 .x7 (s.mem.read64 (s.readReg64 .x0 + 16))).advancePC
  have first := descriptorStep .count image live entry (granted 5)
  have pcA : a.pc = sitePC base 1 := first.2.1.trans (nextAt rfl)
  have grantA : a.mem.canRead (a.readReg64 .x0 + 32) 8 = true := granted 4
  have second := descriptorStep .destination (s := a) image live pcA grantA
  change Observed base [(sitePC base 1, [⟨s.readReg64 .x0 + 32, 8, false⟩])] a b ∧ _ at second
  have pcB : b.pc = sitePC base 2 := second.2.1.trans (nextAt rfl)
  have grantB : b.mem.canRead (b.readReg64 .x0 + 16) 8 = true := granted 2
  have third := descriptorStep .stateExtent (s := b) image live pcB grantB
  change Observed base [(sitePC base 2, [⟨s.readReg64 .x0 + 16, 8, false⟩])] b t ∧ _ at third
  refine ⟨t, first.1.trans (second.1.trans third.1), third.2.1.trans (nextAt rfl),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive RangeGuard : Site → Site → Site → Site → Site → Site → Reg → Prop where
  | destination : RangeGuard 3 4 5 6 7 8 .x4
  | source : RangeGuard 22 23 24 25 26 27 .x5

theorem rangeGuard {a b c d e next : Site} {offset : Reg}
    (kind : RangeGuard a b c d e next offset) {base : Word} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = sitePC base a) :
    let bound := (s.readReg64 .x7).toNat
    let off := (s.readReg64 offset).toNat
    let count := (s.readReg64 .x3).toNat
    let sites := if bound < off then [a, b] else [a, b, c, d, e]
    ∃ t, Observed base (sites.map fun i => (sitePC base i, [])) s t ∧
      t.pc = sitePC base (if bound < off ∨ bound - off < count then 42 else next) ∧
      t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
      t.readReg64 .x2 = s.readReg64 .x2 ∧ t.readReg64 .x3 = s.readReg64 .x3 ∧
      t.readReg64 .x4 = s.readReg64 .x4 ∧ t.readReg64 .x5 = s.readReg64 .x5 := by
  have testOffset : LowerGuard a b 42 .x7 offset := by
    cases kind
    · exact .destinationOffset
    · exact .sourceOffset
  have subRemaining : RegisterStep c .x7 fun u => u.readReg64 .x7 - u.readReg64 offset := by
    cases kind
    · exact .destinationRemaining
    · exact .sourceRemaining
  have testCount : LowerGuard d e 42 .x7 .x3 := by
    cases kind
    · exact .destinationCount
    · exact .sourceCount
  have advanceAB : sitePC base b + 4 = sitePC base c := by cases kind <;> exact nextAt rfl
  have advanceCD : sitePC base c + 4 = sitePC base d := by cases kind <;> exact nextAt rfl
  have advanceEnd : sitePC base e + 4 = sitePC base next := by cases kind <;> exact nextAt rfl
  let extent := s.readReg64 .x7
  let skip := s.readReg64 offset
  let count := s.readReg64 .x3
  let tested := s.setPState (Libp2p.VarintLength.ARM64.compareFlags extent skip)
  have first := lowerGuard testOffset image live entry
  dsimp only
  by_cases short : (s.readReg64 .x7).toNat < (s.readReg64 offset).toNat
  · rw [if_pos short, if_pos (Or.inl short)]
    refine ⟨tested.setPC (sitePC base 42), ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simpa only [if_pos short, List.map_cons, List.map_nil] using first.1
  · let u := tested.setPC (sitePC base c)
    have firstRun : Observed base [(sitePC base a, []), (sitePC base b, [])] s u := by
      simpa only [if_neg short, advanceAB] using first.1
    have second := registerStep subRemaining (s := u) image live rfl
    let v := (u.writeReg64 .x7 (extent - skip)).advancePC
    have secondRun : Observed base [(sitePC base c, [])] u v := second.1
    have vpc : v.pc = sitePC base d := second.2.1.trans advanceCD
    have third := lowerGuard testCount (s := v) image live vpc
    have extentLeft : (extent - skip).toNat = extent.toNat - skip.toNat :=
      Libp2p.Copy.subtraction_nat extent skip (Nat.le_of_not_gt short)
    have value : v.readReg64 .x7 = extent - skip := rfl
    have countValue : v.readReg64 .x3 = count := rfl
    let final := (v.setPState (Libp2p.VarintLength.ARM64.compareFlags (extent - skip) count)).setPC
      (sitePC base (if extent.toNat - skip.toNat < count.toNat then 42 else next))
    have thirdRun : Observed base [(sitePC base d, []), (sitePC base e, [])] v final := by
      have trace := third.1
      rw [value, countValue, extentLeft, advanceEnd] at trace
      simpa only [final, apply_ite (sitePC base)] using trace
    rw [if_neg short]
    refine ⟨final, firstRun.trans (secondRun.trans thirdRun), ?_, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [final, State.setPC, false_or, short, extent, skip, count]

end Libp2p.Copy.ARM64
