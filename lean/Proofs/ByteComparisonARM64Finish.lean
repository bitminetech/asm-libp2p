import Proofs.ByteComparisonARM64Frame
import Proofs.ByteComparisonARM64Guards

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event clear)

def continuation (base : Address) : Address := pcAt base 21

def zeroOutput (s : State) : Memory := s.mem.write64 (s.readReg64 .x3) 0

def mismatchResult (base : Address) (s : State) (valid : Bool) : State :=
  if valid then ((s.setMem (zeroOutput s)).writeReg64 .x0 0).setPC (continuation base)
  else (s.writeReg64 .x0 1).setPC (continuation base)

theorem reject_mismatch {base : Address} {s : State} (image : ImageLoaded base s.mem)
    (pc : s.pc = pcAt base 18) (live : s.status = .Running) :
    Run base [(pcAt base 18, []), (pcAt base 19, [])] s (mismatchResult base s false) := by
  let t := (s.writeReg64 .x0 1).advancePC
  have effect : (program base).evalInst instructions[18]! s = t := rfl
  have first := single image 18 live pc effect
  rw [pc] at first
  have next : t.pc = pcAt base 19 := by
    change s.pc + 4#64 = _
    rw [pc]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  have finish : (program base).evalInst instructions[19]! t = mismatchResult base s false := by
    change t.setPC (t.pc + 8#64) = _
    rw [next]
    simp only [mismatchResult, continuation, Bool.false_eq_true, if_false, pcAt, BitVec.add_assoc]
    rfl
  have last := single (s := t) image 19 live next finish
  rw [next] at last
  exact first.trans last

theorem accept_mismatch {base : Address} {s : State} (image : ImageLoaded base s.mem)
    (outputImage : ImageLoaded base (zeroOutput s))
    (pc : s.pc = pcAt base 15) (live : s.status = .Running)
    (write : s.mem.canWrite (s.readReg64 .x3) 8 = true) :
    Run base [(pcAt base 15, [⟨s.readReg64 .x3, 8, true⟩]), (pcAt base 16, []), (pcAt base 17, [])]
      s (mismatchResult base s true) := by
  let u := (s.setMem (zeroOutput s)).advancePC
  have first := single image 15 live pc (write_zero base s write)
  rw [pc] at first
  have pcU : u.pc = pcAt base 16 := by
    change s.pc + 4#64 = _
    rw [pc]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  let t := (u.writeReg64 .x0 0).advancePC
  have middle : (program base).evalInst instructions[16]! u = t := by
    change (program base).evalInst (clear .x0) u = _
    simp [clear, Program.evalInst, execInstWithSvc, execLogicalShift, shiftVal, shift64,
      evalLogical, State.readReg, State.readReg64, State.writeReg, t]
  have second := single (s := u) outputImage 16 live pcU middle
  rw [pcU] at second
  have pcT : t.pc = pcAt base 17 := by
    change u.pc + 4#64 = _
    rw [pcU]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  have finish : (program base).evalInst instructions[17]! t = mismatchResult base s true := by
    change t.setPC (t.pc + 16#64) = _
    rw [pcT]
    simp only [mismatchResult, continuation, if_true, pcAt, BitVec.add_assoc]
    rfl
  have last := single (s := t) outputImage 17 live pcT finish
  rw [pcT] at last
  exact first.trans (second.trans last)

def restored (s : State) : State :=
  ((s.writeReg64 .sp (s.sp + 16#64)).writeReg64 .x29 (s.mem.read64 s.sp)).writeReg64 .lr
    (s.mem.read64 (s.sp + 8#64))

def returned (s : State) : State := (restored s).setPC (s.mem.read64 (s.sp + 8#64))

theorem exit_frame {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (pc : s.pc = continuation base)
    (live : s.status = .Running) (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true) (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Run base [(continuation base, [⟨s.sp, 8, false⟩, ⟨s.sp + 8#64, 8, false⟩]), (pcAt base 22, [])]
      s (returned s) := by
  let t := (restored s).advancePC
  have effect : (program base).evalInst instructions[21]! s = t := restore_frame base s aligned r0 r1
  have first := single image 21 live pc effect
  rw [pc] at first
  have next : t.pc = pcAt base 22 := by
    change s.pc + 4#64 = _
    rw [pc]
    simp only [continuation, pcAt, BitVec.add_assoc]
    rfl
  have retEffect : (program base).evalInst instructions[22]! t = returned s := by
    rw [return_frame]
    rfl
  have last := single (s := t) image 22 live next retEffect
  rw [next] at last
  exact first.trans last

theorem equal_dispatch {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (pc : s.pc = pcAt base 20) (live : s.status = .Running) :
    Run base [(pcAt base 20, [])] s ((s.writeReg64 .lr (continuation base)).setPC (callee base)) := by
  have first := single image 20 live pc (branch_to_equal base s pc)
  simpa only [pc, accessAt, continuation] using first

end Libp2p.ByteComparison.ARM64
