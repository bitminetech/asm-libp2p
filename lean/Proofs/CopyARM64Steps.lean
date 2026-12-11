import Models.CopyARM64
import Proofs.Copy

namespace Libp2p.Copy.ARM64

open Arm64

set_option linter.unusedSimpArgs false in
theorem loadWord (base : Word) (s : State) (grant : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    (program base).evalInst instructions[31]! s =
      ((s.writeReg64 .x1 (s.readReg64 .x1 + 8)).writeReg64 .x4
        (s.mem.read64 (s.readReg64 .x1))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, extendVal, Memory.readSized, MemWidth.bytes,
    State.writeReg, grant]

set_option linter.unusedSimpArgs false in
theorem storeWord (base : Word) (s : State) (grant : s.mem.canWrite (s.readReg64 .x2) 8 = true) :
    (program base).evalInst instructions[32]! s =
      ((s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x4))).writeReg64 .x2
        (s.readReg64 .x2 + 8)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, extendVal, Memory.writeSized, MemWidth.bytes, grant]

set_option linter.unusedSimpArgs false in
theorem loadByte (base : Word) (s : State) (grant : s.mem.canRead (s.readReg64 .x1) 1 = true) :
    (program base).evalInst instructions[36]! s =
      ((s.writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg64 .x4
        ((s.mem.read8 (s.readReg64 .x1)).zeroExtend 64)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, extendVal, Memory.readSized, MemWidth.bytes,
    State.writeReg, grant]

set_option linter.unusedSimpArgs false in
theorem storeByte (base : Word) (s : State) (grant : s.mem.canWrite (s.readReg64 .x2) 1 = true) :
    (program base).evalInst instructions[37]! s =
      ((s.setMem (s.mem.write8 (s.readReg64 .x2) ((s.readReg64 .x4).truncate 8))).writeReg64 .x2
        (s.readReg64 .x2 + 1)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, extendVal, Memory.writeSized, MemWidth.bytes, grant]

theorem copyWord (base : Word) (s : State)
    (canRead : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (canWrite : s.mem.canWrite (s.readReg64 .x2) 8 = true) :
    let t := (program base).evalInst instructions[32]!
      ((program base).evalInst instructions[31]! s)
    t.mem = s.mem.write64 (s.readReg64 .x2) (s.mem.read64 (s.readReg64 .x1)) ∧
    t.pc = s.pc + 8 ∧ t.status = s.status ∧
    t.readReg64 .x1 = s.readReg64 .x1 + 8 ∧
    t.readReg64 .x2 = s.readReg64 .x2 + 8 := by
  let loaded := ((s.writeReg64 .x1 (s.readReg64 .x1 + 8)).writeReg64 .x4 (s.mem.read64 (s.readReg64 .x1))).advancePC
  have grant : loaded.mem.canWrite (loaded.readReg64 .x2) 8 = true := by
    change s.mem.canWrite (s.readReg64 .x2) 8 = true
    exact canWrite
  dsimp only
  rw [loadWord base s canRead]
  change (_ : State).mem = _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [storeWord base loaded grant]
  simp [loaded, State.advancePC, State.writeReg64, State.setMem, State.readReg64,
    RegFile.read, RegFile.write, BitVec.add_assoc]

theorem copyByte (base : Word) (s : State)
    (canRead : s.mem.canRead (s.readReg64 .x1) 1 = true)
    (canWrite : s.mem.canWrite (s.readReg64 .x2) 1 = true) :
    let t := (program base).evalInst instructions[37]!
      ((program base).evalInst instructions[36]! s)
    t.mem = s.mem.write8 (s.readReg64 .x2) (s.mem.read8 (s.readReg64 .x1)) ∧
    t.pc = s.pc + 8 ∧ t.status = s.status ∧
    t.readReg64 .x1 = s.readReg64 .x1 + 1 ∧
    t.readReg64 .x2 = s.readReg64 .x2 + 1 := by
  let loaded := ((s.writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg64 .x4 ((s.mem.read8 (s.readReg64 .x1)).zeroExtend 64)).advancePC
  have grant : loaded.mem.canWrite (loaded.readReg64 .x2) 1 = true := by
    change s.mem.canWrite (s.readReg64 .x2) 1 = true
    exact canWrite
  dsimp only
  rw [loadByte base s canRead]
  change (_ : State).mem = _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [storeByte base loaded grant]
  simp [loaded, State.advancePC, State.writeReg64, State.setMem, State.readReg64,
    RegFile.read, RegFile.write, BitVec.add_assoc]

end Libp2p.Copy.ARM64
