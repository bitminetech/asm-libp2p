import Requirements.ShellSockaddrARM64
import Proofs.ShellSizeARM64Steps
import Proofs.ShellRoomARM64

namespace Libp2p.ShellSockaddr.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)

theorem load64 (p : Program) (s : State) (rd : Reg) (off : Addr)
    (grant : s.mem.canRead (s.readReg64 .x0 + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false rd (.Offset .x0 off)) s =
      (s.writeReg64 rd (s.mem.read64 (s.readReg64 .x0 + off))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x0 + off) 8 then _ else _) = _
  rw [grant]
  rfl

theorem load32 (p : Program) (s : State) (rd : Reg) (off : Addr)
    (grant : s.mem.canRead (s.readReg64 .x0 + off) 4 = true) :
    p.evalInst (.ldr .W32 .W32 false rd (.Offset .x0 off)) s =
      (s.writeReg64 rd ((s.mem.read32 (s.readReg64 .x0 + off)).setWidth 64)).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x0 + off) 4 then _ else _) = _
  simp only [grant, Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized, State.writeReg,
    BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

theorem loadPair (p : Program) (s : State) (r q : Reg) (off : Addr)
    (first : s.mem.canRead (s.readReg64 .x0 + off) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x0 + off + 8) 8 = true) :
    p.evalInst (.ldp .W64 false r q (.Offset .x0 off)) s =
      ((s.writeReg64 r (s.mem.read64 (s.readReg64 .x0 + off))).writeReg64 q
        (s.mem.read64 (s.readReg64 .x0 + off + 8))).advancePC := by
  change (if !(s.mem.canRead (s.readReg64 .x0 + off) 8 && s.mem.canRead (s.readReg64 .x0 + off + 8) 8) then _ else _) = _
  rw [first, second]
  rfl

theorem store (p : Program) (s : State) (width : MemWidth) (src rn : Reg) (off : Addr)
    (ordinary : rn ≠ .sp) (grant : s.mem.canWrite (s.readReg64 rn + off) width.bytes = true) :
    p.evalInst (.str width src (.Offset rn off)) s =
      (s.setMem (s.mem.writeSized width (s.readReg64 rn + off) (s.readReg64 src))).advancePC := by
  cases rn with
  | sp => exact False.elim (ordinary rfl)
  | xzr =>
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant]
  | gpr index =>
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant]

theorem storePair (p : Program) (s : State) (r q : Reg) (off : Addr)
    (first : s.mem.canWrite (s.readReg64 .x1 + off) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x1 + off + 8) 8 = true) :
    p.evalInst (.stp .W64 r q (.Offset .x1 off)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 .x1 + off) (s.readReg64 r)).write64
        (s.readReg64 .x1 + off + 8) (s.readReg64 q))).advancePC := by
  change (if !(s.mem.canWrite (s.readReg64 .x1 + off) 8 && s.mem.canWrite (s.readReg64 .x1 + off + 8) 8) then _ else _) = _
  rw [first, second]
  rfl

def portStaging (word : Addr) : Addr :=
  ((rev16_64 ((word.setWidth 32).setWidth 64)).setWidth 32).setWidth 64

theorem swapPort (p : Program) (s : State) :
    p.evalInst (.dataProc1 .W32 .REV16 x10 x10) s =
      (s.writeReg64 x10 (portStaging (s.readReg64 x10))).advancePC := by
  change (s.writeReg64 x10 (((portStaging (s.readReg64 x10)).setWidth 32).setWidth 64)).advancePC = _
  simp [portStaging, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

theorem swapPort_low (word : Addr) : (portStaging word).setWidth 16 = networkPort word := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  simp only [portStaging, networkPort, rev16_64, BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : i < 8
  · simp [h, bound, show i < 32 by omega, show 8+i < 32 by omega, show i < 64 by omega, show 8+i < 64 by omega]
  · simp [h, bound, show i < 32 by omega, show i - 8 < 8 by omega, show i < 64 by omega,
      show i-8 < 64 by omega, show i-8 < 32 by omega]

theorem compare (p : Program) (s : State) :
    p.evalInst (.addSubImm .W64 .SUBS .xzr x9 6 false) s =
      (s.setPState (compareFlags (s.readReg64 x9) 6)).advancePC := rfl

theorem branch (p : Program) (s : State) :
    p.evalInst (.bCond .EQ 40) s = if s.pstate.z then s.setPC (s.pc + 40) else s.advancePC := rfl

theorem move32 (p : Program) (s : State) (rd : Reg) (value : BitVec 16) :
    p.evalInst (.moveWide .W32 .MOVZ rd value 0) s = (s.writeReg64 rd (value.setWidth 64)).advancePC := by
  change (s.writeReg .W32 rd (value.setWidth 64 <<< 0)).advancePC = _
  simp [State.writeReg, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

theorem move64 (p : Program) (s : State) (rd : Reg) (value : BitVec 16) :
    p.evalInst (.moveWide .W64 .MOVZ rd value 0) s = (s.writeReg64 rd (value.setWidth 64)).advancePC := by
  change (s.writeReg64 rd (value.setWidth 64 <<< 0)).advancePC = _
  rw [BitVec.shiftLeft_zero]

theorem returnLink (p : Program) (s : State) :
    p.evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := rfl

end Libp2p.ShellSockaddr.ARM64
