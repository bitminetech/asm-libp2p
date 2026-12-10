import Models.YamuxHeaderARM64

namespace Libp2p.YamuxHeader.ARM64

open Arm64

theorem eval_load_type (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x0 0)) s =
      (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg,
    evalAddrMode, readable, Memory.readSized, State.writeReg]

theorem eval_load_flags (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x10 (.Offset .x1 0)) s =
      (s.writeReg64 .x10 (s.mem.read64 (s.readReg64 .x1))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, readable, Memory.readSized, State.writeReg]

theorem eval_load_id (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x11 (.Offset .x2 0)) s =
      (s.writeReg64 .x11 (s.mem.read64 (s.readReg64 .x2))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, readable, Memory.readSized, State.writeReg]

theorem eval_load_length (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x12 (.Offset .x3 0)) s =
      (s.writeReg64 .x12 (s.mem.read64 (s.readReg64 .x3))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, readable, Memory.readSized, State.writeReg]

theorem eval_store_zero (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x4) 1 = true) :
    (program base).evalInst (.str .B8 .xzr (.Offset .x4 0)) s =
      (s.setMem (s.mem.write8 (s.readReg64 .x4) 0)).advancePC := by
  change s.mem.canWrite (s.regs.read 4#5) 1 = true at writable
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, writable, Memory.writeSized, State.readReg64]

end Libp2p.YamuxHeader.ARM64
