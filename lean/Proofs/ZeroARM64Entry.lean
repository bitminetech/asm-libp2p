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

end Libp2p.Zero.ARM64
