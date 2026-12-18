import Proofs.NsMixHashARM64Fetch

namespace Libp2p.NsMixHash.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false

theorem effect0 (d : Relocation) (s : State)
    (aligned : s.spAligned = true)
    (p0 : s.mem.canWrite (s.sp + 18446744073709551600#64) 8 = true)
    (p1 : s.mem.canWrite (s.sp + 18446744073709551600#64 + 8#64) 8 = true) :
    retire d 0 s = ((s.setMem ((s.mem.write64 (s.sp + 18446744073709551600#64) (s.readReg64 .x29)).write64 (s.sp + 18446744073709551600#64 + 8#64) (s.readReg64 .lr))).writeReg64 .sp (s.sp + 18446744073709551600#64)).advancePC := by
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect1 (d : Relocation) (s : State) :
    retire d 1 s = (s.writeReg64 .x29 s.sp).advancePC := by
  simp [retire, instructions, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
    evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.add_comm] <;> rfl

theorem effect2 (d : Relocation) (s : State)
    (p0 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true) :
    retire d 2 s = ((s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x1))).writeReg64 .x10 (s.mem.read64 (s.readReg64 .x1 + 8#64))).advancePC := by
  simp [State.readReg64] at p0 p1
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect3 (d : Relocation) (s : State)
    (p0 : s.mem.canWrite (s.readReg64 .x0 + 24#64) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x0 + 24#64 + 8#64) 8 = true) :
    retire d 3 s = (s.setMem ((s.mem.write64 (s.readReg64 .x0 + 24#64) (s.readReg64 .x9)).write64 (s.readReg64 .x0 + 24#64 + 8#64) (s.readReg64 .x10))).advancePC := by
  simp [State.readReg64] at p0 p1
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect4 (d : Relocation) (s : State)
    (p0 : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x1 + 16#64 + 8#64) 8 = true) :
    retire d 4 s = ((s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x1 + 16#64))).writeReg64 .x10 (s.mem.read64 (s.readReg64 .x1 + 16#64 + 8#64))).advancePC := by
  simp [State.readReg64] at p0 p1
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect5 (d : Relocation) (s : State)
    (p0 : s.mem.canWrite (s.readReg64 .x0 + 40#64) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x0 + 40#64 + 8#64) 8 = true) :
    retire d 5 s = (s.setMem ((s.mem.write64 (s.readReg64 .x0 + 40#64) (s.readReg64 .x9)).write64 (s.readReg64 .x0 + 40#64 + 8#64) (s.readReg64 .x10))).advancePC := by
  simp [State.readReg64] at p0 p1
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect6 (d : Relocation) (s : State) :
    retire d 6 s = (s.writeReg64 .lr (s.pc+4)).setPC (s.pc + MplexHeader.ARM64.branchDisplacement d) := by
  rfl

theorem effect7 (d : Relocation) (s : State)
    (aligned : s.spAligned = true)
    (p0 : s.mem.canRead (s.sp) 8 = true)
    (p1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    retire d 7 s = (((s.writeReg64 .sp (s.sp + 16#64)).writeReg64 .x29 (s.mem.read64 (s.sp))).writeReg64 .lr (s.mem.read64 (s.sp + 8#64))).advancePC := by
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect8 (d : Relocation) (s : State) :
    retire d 8 s = s.setPC (s.readReg64 .lr) := by
  rfl



end Libp2p.NsMixHash.ARM64
