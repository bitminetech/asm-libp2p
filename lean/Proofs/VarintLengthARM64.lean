import Models.VarintLengthARM64

namespace Libp2p.VarintLength.ARM64

open Arm64

theorem load_effect (base : BitVec 64) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s =
      (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x0 + 0) 8 then _ else _) = _
  simp [grant, Memory.readSized, State.writeReg]

theorem shift_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x2 .x2 7 63) s =
      (s.writeReg64 .x2 (s.readReg64 .x2 >>> 7)).advancePC := by
  rfl

theorem store_effect (base : BitVec 64) (s : State)
    (grant : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    (program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x3))).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x1 + 0) 8 then _ else _) = _
  simp [grant, Memory.writeSized]

theorem initialize_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0) s =
      (s.writeReg64 .x3 1).advancePC := by
  rfl

theorem zero_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s =
      (s.writeReg64 .x0 0).advancePC := by
  rfl

theorem return_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by
  rfl

end Libp2p.VarintLength.ARM64
