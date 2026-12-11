import Proofs.ZeroARM64Exit

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)

def descriptor (s : State) : WordJob :=
  ⟨s.mem.read64 (s.readReg64 .x0), s.mem.read64 (s.readReg64 .x0 + 8#64),
    s.mem.read64 (s.readReg64 .x0 + 16#64)⟩

def readable (s : State) : Prop :=
  s.mem.canRead (s.readReg64 .x0) 8 = true ∧
    s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true ∧
    s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true

theorem offsetGuard {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 0) (granted : readable s) :
    let j := descriptor s
    let t := (((s.writeReg64 .x2 j.extent).writeReg64 .x3 j.offset).setPState
      (compareFlags j.extent j.offset)).setPC
        (pcAt base (if j.extent.toNat < j.offset.toNat then 24 else 4))
    Run base [0, 1, 2, 3] s t := by
  let j := descriptor s
  let extent := (s.writeReg64 .x2 j.extent).advancePC
  let offset := (extent.writeReg64 .x3 j.offset).advancePC
  let tested := (offset.setPState (compareFlags j.extent j.offset)).advancePC
  have first : Run base [0] s extent := single 0 image live entry (load_extent base s granted.1)
  have next : Run base [1] extent offset := single 1 image live (by
    change s.pc + 4#64 = _
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (load_offset base extent granted.2.1)
  have pcCmp : offset.pc = pcAt base 2 := by
    change s.pc + 4#64 + 4#64 = _
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl
  have guard := validationCompare .extent base offset
  dsimp only at guard
  have cmp : Run base [2] offset tested := single 2 image live pcCmp guard.1
  have branch : Run base [3] tested (tested.setPC
      (pcAt base (if j.extent.toNat < j.offset.toNat then 24 else 4))) := by
    refine single 3 image live ?_ ?_
    · change s.pc + 4#64 + 4#64 + 4#64 = _
      rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl
    · have effect := guard.2
      change (program base).evalInst instructions[3]! tested =
        (if j.extent.toNat < j.offset.toNat then tested.setPC (tested.pc + 84#64)
        else tested.advancePC) at effect
      change (program base).evalInst instructions[3]! tested = _
      rw [effect]
      split <;> apply congrArg tested.setPC <;>
        change s.pc + 4#64 + 4#64 + 4#64 + _ = pcAt base _ <;>
        rw [entry] <;> simp only [pcAt, BitVec.add_assoc] <;> rfl
  exact first.trans (next.trans (cmp.trans branch))

theorem countGuard {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 4)
    (granted : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true) :
    let left := s.readReg64 .x2 - s.readReg64 .x3
    let count := s.mem.read64 (s.readReg64 .x0 + 16#64)
    let t := (((s.writeReg64 .x2 left).writeReg64 .x4 count).setPState
      (compareFlags left count)).setPC (pcAt base (if left.toNat < count.toNat then 24 else 8))
    Run base [4, 5, 6, 7] s t := by
  let left := s.readReg64 .x2 - s.readReg64 .x3
  let count := s.mem.read64 (s.readReg64 .x0 + 16#64)
  let reduced := (s.writeReg64 .x2 left).advancePC
  let loaded := (reduced.writeReg64 .x4 count).advancePC
  let tested := (loaded.setPState (compareFlags left count)).advancePC
  have first : Run base [4] s reduced := single 4 image live entry (by
    change (program base).evalInst (.addSubShift .W64 .SUB .x2 .x2 .x3 .LSL 0) s = reduced
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub,
      State.readReg, State.writeReg, reduced, left, Libp2p.Copy.ARM64.subtract])
  have second : Run base [5] reduced loaded := single 5 image live (by
    change s.pc + 4#64 = _
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (load_count base reduced granted)
  have guard := validationCompare .count base loaded
  dsimp only at guard
  have cmp : Run base [6] loaded tested := single 6 image live (by
    change s.pc + 4#64 + 4#64 = _
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) guard.1
  have branch : Run base [7] tested (tested.setPC
      (pcAt base (if left.toNat < count.toNat then 24 else 8))) := by
    refine single 7 image live ?_ ?_
    · change s.pc + 4#64 + 4#64 + 4#64 = _
      rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl
    · have effect := guard.2
      change (program base).evalInst instructions[7]! tested =
        (if left.toNat < count.toNat then tested.setPC (tested.pc + 68#64)
        else tested.advancePC) at effect
      change (program base).evalInst instructions[7]! tested = _
      rw [effect]
      split <;> apply congrArg tested.setPC <;>
        change s.pc + 4#64 + 4#64 + 4#64 + _ = pcAt base _ <;>
        rw [entry] <;> simp only [pcAt, BitVec.add_assoc] <;> rfl
  exact first.trans (second.trans (cmp.trans branch))

theorem selectLoop {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 8) :
    ∃ t, Run base [8, 9, 10] s t ∧
      t.pc = pcAt base (loopSite (decide ((s.readReg64 .x3 &&& 7#64) = 0#64))) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.readReg64 .x1 = s.readReg64 .x1 + s.readReg64 .x3 ∧ t.readReg64 .x4 = s.readReg64 .x4 := by
  let added := (s.writeReg64 .x1 (s.readReg64 .x1 + s.readReg64 .x3)).advancePC
  let bits := s.readReg64 .x3 &&& 7#64
  let flags : PState := ⟨bits.msb, bits == 0#64, false, false⟩
  let tested := (added.setPState flags).advancePC
  have first : Run base [8] s added := single 8 image live entry (by
    change (program base).evalInst (.addSubShift .W64 .ADD .x1 .x1 .x3 .LSL 0) s = added
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub,
      State.readReg, State.writeReg, added, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm])
  have second : Run base [9] added tested := single 9 image live (by
    change s.pc + 4#64 = _
    rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl) (by rfl)
  let target := pcAt base (loopSite (decide (bits = 0#64)))
  have branch : Run base [10] tested (tested.setPC target) := by
    refine single 10 image live ?_ ?_
    · change s.pc + 4#64 + 4#64 = _
      rw [entry]; simp only [pcAt, BitVec.add_assoc]; rfl
    · change (if !(bits == 0#64) then tested.setPC (tested.pc + 28#64)
        else tested.advancePC) = _
      by_cases aligned : bits = 0#64
      · rw [if_neg (by simp [aligned])]
        apply congrArg tested.setPC
        change s.pc + 4#64 + 4#64 + 4#64 = target
        rw [entry]
        simp only [target, aligned, decide_true, loopSite, if_true, pcAt, BitVec.add_assoc]
        rfl
      · rw [if_pos (by simp [aligned])]
        apply congrArg tested.setPC
        change s.pc + 4#64 + 4#64 + 28#64 = target
        rw [entry]
        simp only [target, aligned, decide_false, loopSite, Bool.false_eq_true, if_false, pcAt,
          BitVec.add_assoc]
        rfl
  exact ⟨_, first.trans (second.trans branch), rfl, rfl, rfl, rfl, rfl, rfl⟩

def setupSites (j : WordJob) : List Site :=
  [0, 1, 2, 3] ++
    if j.extent.toNat < j.offset.toNat then [] else
      [4, 5, 6, 7] ++ if valid j then [8, 9, 10] else []

theorem prepare {base : Address} {s : State} (image : ImageLoaded base s.mem)
    (live : s.status = .Running) (entry : s.pc = pcAt base 0) (granted : readable s) :
    let j := descriptor s
    let wide := decide ((j.offset &&& 7#64) = 0#64)
    ∃ t, Run base (setupSites j) s t ∧ t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 .lr = s.readReg64 .lr ∧
      (if valid j then
        t.pc = pcAt base (loopSite wide) ∧
        t.readReg64 .x1 = s.readReg64 .x1 + j.offset ∧ t.readReg64 .x4 = j.count
      else t.pc = pcAt base 24) := by
  let j := descriptor s
  dsimp only
  have first := offsetGuard image live entry granted
  dsimp only at first
  change Run base [0, 1, 2, 3] s
    ((((s.writeReg64 .x2 j.extent).writeReg64 .x3 j.offset).setPState
      (compareFlags j.extent j.offset)).setPC
        (pcAt base (if j.extent.toNat < j.offset.toNat then 24 else 4))) at first
  by_cases short : j.extent.toNat < j.offset.toNat
  · have bad : valid j = false := by
      have yes : ¬ j.offset ≤ j.extent := by
        change ¬j.offset.toNat ≤ j.extent.toNat
        omega
      simp [valid, yes]
    rw [if_pos short] at first
    refine ⟨(((s.writeReg64 .x2 j.extent).writeReg64 .x3 j.offset).setPState
      (compareFlags j.extent j.offset)).setPC (pcAt base 24), ?_, rfl, rfl, rfl, ?_⟩
    · simpa only [setupSites, show (descriptor s) = j by rfl, if_pos short, List.append_nil] using first
    · simp only [show (descriptor s) = j by rfl, bad, Bool.false_eq_true, if_false]
      rfl
  · rw [if_neg short] at first
    let u := (((s.writeReg64 .x2 j.extent).writeReg64 .x3 j.offset).setPState
      (compareFlags j.extent j.offset)).setPC (pcAt base 4)
    have second := countGuard (s := u) image live rfl granted.2.2
    dsimp only at second
    let remaining := j.extent - j.offset
    let v := ((u.writeReg64 .x2 remaining).writeReg64 .x4 j.count).setPState
      (compareFlags remaining j.count)
    change Run base [4, 5, 6, 7] u
      (v.setPC (pcAt base (if remaining.toNat < j.count.toNat then 24 else 8))) at second
    have fits : j.offset ≤ j.extent := by
      change j.offset.toNat ≤ j.extent.toNat
      omega
    by_cases tooMany : remaining.toNat < j.count.toNat
    · have bad : valid j = false := by
        have no : ¬ j.count ≤ remaining := by
          change ¬j.count.toNat ≤ remaining.toNat
          omega
        simp [valid, fits, remaining, no]
      rw [if_pos tooMany] at second
      refine ⟨v.setPC (pcAt base 24), ?_, rfl, rfl, rfl, ?_⟩
      · simpa only [setupSites, show (descriptor s) = j by rfl, if_neg short, bad,
          Bool.false_eq_true, if_false, List.append_nil] using first.trans second
      · simp only [show (descriptor s) = j by rfl, bad, Bool.false_eq_true, if_false]
        rfl
    · have good : valid j = true := by
        have yes : j.count ≤ remaining := by
          change j.count.toNat ≤ remaining.toNat
          omega
        simp [valid, fits, remaining, yes]
      rw [if_neg tooMany] at second
      obtain ⟨t, rest, pc, mem, status, link, address, count⟩ :=
        selectLoop (s := v.setPC (pcAt base 8)) image live rfl
      refine ⟨t, ?_, mem, status, link, ?_⟩
      · simpa only [setupSites, show (descriptor s) = j by rfl, if_neg short, good,
          if_true, List.append_assoc] using first.trans (second.trans rest)
      · simpa only [show (descriptor s) = j by rfl, good, if_true] using And.intro pc (And.intro address count)

end Libp2p.Zero.ARM64
