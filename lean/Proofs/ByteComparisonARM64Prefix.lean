import Proofs.ByteComparisonARM64Steps

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event x5)
open Libp2p.VarintLength.ARM64 (compareFlags)

def frameBase (s : State) : Address := s.sp + 0xfffffffffffffff0#64

def frameMemory (s : State) : Memory :=
  (s.mem.write64 (frameBase s) (s.readReg64 .x29)).write64 (frameBase s + 8#64) (s.readReg64 .lr)

def framed (base : Address) (s : State) : State :=
  (((s.setMem (frameMemory s)).writeReg64 .sp (frameBase s)).writeReg64 .x29 (frameBase s)).setPC
    (pcAt base 2)

def frameEvents (base : Address) (s : State) : List Event :=
  [(pcAt base 0, [⟨frameBase s, 8, true⟩, ⟨frameBase s + 8#64, 8, true⟩]),
   (pcAt base 1, [])]

def leftLength (s : State) : Address := s.mem.read64 (s.readReg64 .x0 + 32#64)
def rightLength (s : State) : Address := s.mem.read64 (s.readReg64 .x0 + 40#64)

def afterLengths (base : Address) (s : State) : State :=
  let a := leftLength s
  let b := rightLength s
  (((s.writeReg64 .x4 a).writeReg64 x5 b).setPState (compareFlags a b)).setPC
    (if a = b then pcAt base 20 else pcAt base 5)

def lengthEvents (base : Address) (s : State) : List Event :=
  [(pcAt base 2, [⟨s.readReg64 .x0 + 32#64, 8, false⟩,
                 ⟨s.readReg64 .x0 + 40#64, 8, false⟩]),
   (pcAt base 3, []), (pcAt base 4, [])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
theorem check_lengths {base : Address} {s : State} (image : ImageLoaded base s.mem)
    (pc : s.pc = pcAt base 2) (live : s.status = .Running)
    (r0 : s.mem.canRead (s.readReg64 .x0 + 32#64) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x0 + 40#64) 8 = true) :
    Run base (lengthEvents base s) s (afterLengths base s) := by
  let a := leftLength s
  let b := rightLength s
  let t := ((s.writeReg64 .x4 a).writeReg64 x5 b).advancePC
  have one : Run base [(lengthEvents base s)[0]'(by change 0 < 3; decide)] s t := by
    have r1' : s.mem.canRead (s.readReg64 .x0 + 32#64 + 8#64) 8 = true := by
      simpa only [BitVec.add_assoc] using r1
    have pair := load_pair .lengths base s r0 r1'
    have effect : (program base).evalInst instructions[2]! s = t := by
      simpa only [BitVec.add_assoc] using pair
    have got := single image 2 live pc effect
    rw [pc] at got
    exact got
  have pcT : t.pc = pcAt base 3 := by
    change s.pc + 4#64 = _
    rw [pc]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  let u := (t.setPState (compareFlags a b)).advancePC
  have two : Run base [(lengthEvents base s)[1]'(by change 1 < 3; decide)] t u := by
    have effect : (program base).evalInst instructions[3]! t = u := by
      exact compare .lengths base t
    have got := single (s := t) image 3 live pcT effect
    rw [pcT] at got
    exact got
  have pcU : u.pc = pcAt base 4 := by
    change t.pc + 4#64 = _
    rw [pcT]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  have three : Run base [(lengthEvents base s)[2]'(by change 2 < 3; decide)] u (afterLengths base s) := by
    have effect : (program base).evalInst instructions[4]! u = afterLengths base s := by
      rw [branch_equal base u a b rfl]
      by_cases e : a = b
      · rw [if_pos e]
        change u.setPC (u.pc + 64#64) = _
        rw [pcU]
        have next : pcAt base 4 + 64#64 = pcAt base 20 := by
          simp only [pcAt, BitVec.add_assoc]
          rfl
        rw [next]
        simp only [afterLengths, if_pos (show leftLength s = rightLength s from e)]
        rfl
      · rw [if_neg e]
        have next : u.pc + 4#64 = pcAt base 5 := by
          rw [pcU]
          simp only [pcAt, BitVec.add_assoc]
          rfl
        change u.setPC (u.pc + 4#64) = _
        rw [next]
        simp only [afterLengths, if_neg (show leftLength s ≠ rightLength s from e)]
        rfl
    have got := single (s := u) image 4 live pcU effect
    rw [pcU] at got
    exact got
  exact one.trans (two.trans three)

end Libp2p.ByteComparison.ARM64
