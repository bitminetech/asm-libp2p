import Models.ShellEntryARM64
import Proofs.VarintLengthARM64
import Proofs.ShellEntryReference

namespace Libp2p.ShellEntry.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry StepsN)

@[simp] theorem load (base : BitVec 64) (s : State) (rd : Reg) (offset : BitVec 64)
    (grant : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false rd (.Offset .x0 offset)) s =
      (s.writeReg64 rd (s.mem.read64 (s.readReg64 .x0 + offset))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x0 + offset) 8 then _ else _) = _
  simp [grant, Memory.readSized, State.writeReg]

@[simp] theorem cmp (base : BitVec 64) (s : State) (rn rm : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 rn) (s.readReg64 rm))).advancePC := by
  change (s.setPState (compareFlags (s.readReg64 rn) (s.readReg64 rm <<< 0))).advancePC = _
  rw [BitVec.shiftLeft_zero]

@[simp] theorem move (base : BitVec 64) (s : State) (r : Reg) (n : BitVec 16) (shift : Nat) :
    (program base).evalInst (.moveWide .W64 .MOVZ r n shift) s =
      (s.writeReg64 r (n.setWidth 64 <<< shift)).advancePC := by
  rfl

@[simp] theorem and_imm (base : BitVec 64) (s : State) (rd rn : Reg) (mask : BitVec 64) :
    (program base).evalInst (.logicalImm .W64 .AND rd rn mask) s =
      (s.writeReg64 rd (s.readReg64 rn &&& mask)).advancePC := by
  rfl

@[simp] theorem madd (base : BitVec 64) (s : State) (rd rn rm ra : Reg) :
    (program base).evalInst (.dataProc3 .W64 .MADD rd rn rm ra) s =
      (s.writeReg64 rd (s.readReg64 ra + s.readReg64 rn * s.readReg64 rm)).advancePC := by
  rfl

@[simp] theorem store (base : BitVec 64) (s : State) (rd rn : Reg)
    (notSP : rn ≠ .sp) (grant : s.mem.canWrite (s.readReg64 rn) 8 = true) :
    (program base).evalInst (.str .X64 rd (.Offset rn 0#64)) s =
      (s.setMem (s.mem.write64 (s.readReg64 rn) (s.readReg64 rd))).advancePC := by
  cases rn with
  | sp => exact False.elim (notSP rfl)
  | xzr =>
      simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.writeSized, grant]
  | gpr idx =>
      simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.writeSized, grant]

@[simp] theorem ret (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by
  rfl

end Libp2p.ShellEntry.ARM64
