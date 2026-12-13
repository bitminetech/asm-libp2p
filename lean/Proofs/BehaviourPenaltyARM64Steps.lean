import Models.BehaviourPenaltyARM64
import Reference.BehaviourPenalty

namespace Libp2p.BehaviourPenalty.ARM64

open Arm64

set_option maxRecDepth 100000
set_option maxHeartbeats 500000

def convert (s : State) : State :=
  let value := fixedToFp fpFormat64 true .RNE 0 (s.readReg64 x1)
  ((s.writeVReg64 1 value.1).orFpsr value.2).advancePC

def add (s : State) : State :=
  let value := fpAdd fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
  ((s.writeVReg64 0 value.1).orFpsr value.2).advancePC

theorem loadCount (base : Val) (s : State) (grant : s.mem.canRead (s.readReg64 x1) 8 = true) :
    (program base).evalInst instructions[0] s =
      (s.writeReg64 x1 (s.mem.read64 (s.readReg64 x1))).advancePC := by
  change (program base).evalInst (.ldr .W64 .X64 false x1 (.Offset x1 0)) s = _
  have ok : s.mem.canRead (s.regs.read 1#5) 8 = true := grant
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, x1, Memory.readSized, State.readReg64, ok, State.writeReg]

theorem convertCount (base : Val) (s : State) :
    (program base).evalInst instructions[1] s = convert s := by
  rfl

theorem loadCounter (base : Val) (s : State) (grant : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst instructions[2] s =
      (s.writeVReg64 0 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  change (program base).evalInst (.ldrSimd .D64 0 (.Offset .x0 0)) s = _
  have addr : evalAddrMode s (.Offset .x0 0) = (s.readReg64 .x0, none) := by
    simp [evalAddrMode, State.readReg64]
  simp only [Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, Reg.x0, Bool.not_true, Bool.false_eq_true, if_false,
    addr, SimdMemSize.bytes, grant]
  rfl

theorem addCounter (base : Val) (s : State) :
    (program base).evalInst instructions[3] s = add s := by
  rfl

theorem storeCounter (base : Val) (s : State) (grant : s.mem.canWrite (s.readReg64 .x0) 8 = true) :
    (program base).evalInst instructions[4] s =
      (s.setMem (s.mem.write64 (s.readReg64 .x0) (s.readVReg64 0))).advancePC := by
  change (program base).evalInst (.strSimd .D64 0 (.Offset .x0 0)) s = _
  have addr : evalAddrMode s (.Offset .x0 0) = (s.readReg64 .x0, none) := by
    simp [evalAddrMode, State.readReg64]
  simp only [Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, Reg.x0, Bool.not_true, Bool.false_eq_true, if_false,
    addr, SimdMemSize.bytes, grant]
  rfl

theorem zeroStatus (base : Val) (s : State) :
    (program base).evalInst instructions[5] s = (s.writeReg64 .x0 0).advancePC := by rfl

theorem returnLink (base : Val) (s : State) :
    (program base).evalInst instructions[6] s = s.setPC (s.readReg64 .lr) := by rfl

end Libp2p.BehaviourPenalty.ARM64
