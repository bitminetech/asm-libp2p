import Requirements.ShellAddressARM64
import Proofs.ShellSockaddrARM64Steps

namespace Libp2p.ShellAddress.ARM64
open Arm64
open ShellSockaddr (Layout)
open ShellSockaddr.ARM64 (Addr portStaging swapPort_low)
open ShellRoom.ARM64 (read_write_gpr)
set_option linter.unusedSimpArgs false

theorem read32 (p : Program) (s : State) (base rd : Reg) (off : Addr)
    (ordinary : base ≠ .sp) (grant : s.mem.canRead (s.readReg64 base + off) 4 = true) :
    p.evalInst (.ldr .W32 .W32 false rd (.Offset base off)) s =
      (s.writeReg64 rd ((s.mem.read32 (s.readReg64 base + off)).setWidth 64)).advancePC := by
  cases base with
  | sp => exact False.elim (ordinary rfl)
  | xzr | gpr =>
    simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, AddrMode.baseReg, checkAddrSPAligned,
      checkRegSPAligned, grant, Memory.readSized, State.writeReg, BitVec.truncate, BitVec.zeroExtend,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

theorem read16 (p : Program) (s : State) (base rd : Reg) (off : Addr)
    (ordinary : base ≠ .sp) (grant : s.mem.canRead (s.readReg64 base + off) 2 = true) :
    p.evalInst (.ldr .W32 .H16 false rd (.Offset base off)) s =
      (s.writeReg64 rd ((s.mem.read16 (s.readReg64 base + off)).setWidth 64)).advancePC := by
  cases base with
  | sp => exact False.elim (ordinary rfl)
  | xzr | gpr =>
    simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, AddrMode.baseReg, checkAddrSPAligned,
      checkRegSPAligned, grant, Memory.readSized, State.writeReg, BitVec.truncate, BitVec.zeroExtend,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

theorem writePair (p : Program) (s : State) (r q : Reg) (off : Addr)
    (first : s.mem.canWrite (s.readReg64 .x2 + off) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x2 + off + 8) 8 = true) :
    p.evalInst (.stp .W64 r q (.Offset .x2 off)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 .x2 + off) (s.readReg64 r)).write64
        (s.readReg64 .x2 + off + 8) (s.readReg64 q))).advancePC := by
  change (if !(s.mem.canWrite (s.readReg64 .x2 + off) 8 && s.mem.canWrite (s.readReg64 .x2 + off + 8) 8) then _ else _) = _
  rw [first, second]
  rfl

def compare32 (x y : BitVec 32) : PState := (AddWithCarry32 x (~~~y) true).2

theorem compare32_zero (x y : BitVec 32) : (compare32 x y).z = (x == y) := by
  change (((1#33 + ((~~~y).setWidth 33 + x.setWidth 33)).setWidth 32 : BitVec 32) == 0) = (x == y)
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 33)]
  rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq]
  change (1#32 + (~~~y + x) == 0#32) = (x == y)
  have identity : 1#32 + (~~~y + x) = x - y := calc
    _ = x + (~~~y + 1#32) := by ac_rfl
    _ = x - y := by rw [← BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]
  rw [identity]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

theorem cmpImmediate (p : Program) (s : State) (r : Reg) (c : BitVec 12) :
    p.evalInst (.addSubImm .W32 .SUBS .xzr r c false) s =
      (s.setPState (compare32 ((s.readReg64 r).setWidth 32) (c.setWidth 32))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.writeReg64,
    State.readReg, compare32, BitVec.truncate, BitVec.zeroExtend,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  cases s <;> cases r <;> rfl

theorem cmpRegister (p : Program) (s : State) (r q : Reg) :
    p.evalInst (.addSubShift .W32 .SUBS .xzr r q .LSL 0) s =
      (s.setPState (compare32 ((s.readReg64 r).setWidth 32) ((s.readReg64 q).setWidth 32))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.writeReg64, shiftVal, shift32,
    State.readReg, compare32, BitVec.truncate, BitVec.zeroExtend,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  cases s <;> cases r <;> cases q <;> rfl

theorem branchEq (p : Program) (s : State) (d : Addr) :
    p.evalInst (.bCond .EQ d) s = if s.pstate.z then s.setPC (s.pc + d) else s.advancePC := rfl

theorem branchNe (p : Program) (s : State) (d : Addr) :
    p.evalInst (.bCond .NE d) s = if !s.pstate.z then s.setPC (s.pc + d) else s.advancePC := rfl

theorem branchNonzero (p : Program) (s : State) (r : Reg) (d : Addr) :
    p.evalInst (.cbz .W64 true r d) s = if s.readReg64 r != 0 then s.setPC (s.pc + d) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg]

theorem lsr32 (p : Program) (s : State) :
    p.evalInst (.bitfield .W64 .UBFM x11 x12 32 63) s =
      (s.writeReg64 x11 (s.readReg64 x12 >>> 32)).advancePC := rfl

theorem marker (p : Program) (s : State) :
    p.evalInst (.moveWide .W32 .MOVZ x13 65535 16) s =
      (s.writeReg64 x13 0xffff0000).advancePC := rfl

theorem branchAlways (p : Program) (s : State) (d : Addr) :
    p.evalInst (.b d) s = s.setPC (s.pc + d) := rfl

theorem port_exact (w : BitVec 16) :
    portStaging (w.setWidth 64) = portablePort w := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  by_cases low : i < 16
  · have h := congrArg (fun x : BitVec 16 => x.getLsbD i) (ShellSockaddr.ARM64.swapPort_low (w.setWidth 64))
    simpa [BitVec.getLsbD_setWidth, low, bound, portablePort] using h
  · simp only [portStaging, portablePort, rev16_64, BitVec.getLsbD_append,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', low, bound, decide_true, decide_false,
      Bool.true_and, Bool.false_and]
    by_cases a32 : i < 32
    · by_cases a24 : i < 24 <;>
        simp (disch := omega) [a32, a24, show ¬i < 8 by omega, show ¬i - 8 < 8 by omega]
    · simp (disch := omega) [a32, ShellSockaddr.networkPort, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']

theorem mappedWord (w : Addr) : ((w >>> (32 : Nat)).setWidth 32).setWidth 64 = w >>> (32 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  by_cases low : i < 32
  · simp [BitVec.getLsbD_setWidth, fit, low]
  · simp (disch := omega) [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, low]

end Libp2p.ShellAddress.ARM64
