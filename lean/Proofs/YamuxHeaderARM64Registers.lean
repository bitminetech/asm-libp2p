import Proofs.YamuxHeaderARM64Invocation

namespace Libp2p.YamuxHeader.ARM64
open Arm64

theorem loadInputs_preserves_register (base : BitVec 64) (s : State) (i : BitVec 5)
    (i9 : i ≠ 9) (i10 : i ≠ 10) (i11 : i ≠ 11) (i12 : i ≠ 12)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    (loadInputs base s).regs.read i = s.regs.read i := by
  change s.mem.canRead (s.regs.read 0#5) 8 = true at r0
  change s.mem.canRead (s.regs.read 1#5) 8 = true at r1
  change s.mem.canRead (s.regs.read 2#5) 8 = true at r2
  change s.mem.canRead (s.regs.read 3#5) 8 = true at r3
  simp_all [loadInputs, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, State.writeReg,
    State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write]

set_option maxHeartbeats 3000000 in
theorem storeFields_preserves_register (base : BitVec 64) (s : State) (i : BitVec 5)
    (i0 : i ≠ 0) (i10 : i ≠ 10) (i11 : i ≠ 11) (i12 : i ≠ 12)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true) :
    (storeFields base s).regs.read i = s.regs.read i := by
  change s.mem.canWrite (s.regs.read 4#5) 1 = true at h0
  change s.mem.canWrite (s.regs.read 4#5 + 1) 1 = true at h1
  change s.mem.canWrite (s.regs.read 4#5 + 2) 2 = true at h2
  change s.mem.canWrite (s.regs.read 4#5 + 4) 4 = true at h4
  change s.mem.canWrite (s.regs.read 4#5 + 8) 4 = true at h8
  simp_all (config := {maxSteps := 1000000}) [storeFields, Program.evalInst, execInstWithSvc,
    execStr, execDataProc1, execMoveWide, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, State.writeReg, State.writeReg64,
    State.setMem, State.advancePC, State.readReg, State.readReg32, State.readReg64,
    RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]

theorem executeCall_preserves_register (base : BitVec 64) (s : State) (i : BitVec 5)
    (i0 : i ≠ 0) (i9 : i ≠ 9) (i10 : i ≠ 10) (i11 : i ≠ 11) (i12 : i ≠ 12)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true) :
    (executeCall base s).regs.read i = s.regs.read i := by
  let pre := loadInputs base s
  obtain ⟨_, _, _, _, hm, _, _, hp, _⟩ := loadInputs_effect base s r0 r1 r2 r3
  have w0 : pre.mem.canWrite (pre.readReg64 .x4) 1 = true := by simpa [pre, hm, hp] using h0
  have w1 : pre.mem.canWrite (pre.readReg64 .x4 + 1) 1 = true := by simpa [pre, hm, hp] using h1
  have w2 : pre.mem.canWrite (pre.readReg64 .x4 + 2) 2 = true := by simpa [pre, hm, hp] using h2
  have w4 : pre.mem.canWrite (pre.readReg64 .x4 + 4) 4 = true := by simpa [pre, hm, hp] using h4
  have w8 : pre.mem.canWrite (pre.readReg64 .x4 + 8) 4 = true := by simpa [pre, hm, hp] using h8
  change ((program base).evalInst (.ret .lr) (storeFields base pre)).regs.read i = _
  rw [eval_return]
  change (storeFields base pre).regs.read i = _
  exact (storeFields_preserves_register base pre i i0 i10 i11 i12 w0 w1 w2 w4 w8).trans
    (loadInputs_preserves_register base s i i9 i10 i11 i12 r0 r1 r2 r3)

end Libp2p.YamuxHeader.ARM64
