import Models.IdxAddARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellAddressARM64Steps

namespace Libp2p.IdxAdd.ARM64

open Arm64

private abbrev Val := BitVec 64
open Libp2p.VarintLength.ARM64 (compareFlags)

def write (s : State) (r : Reg) (value : Val) : State := (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def stepEffect (s : State) (i : Nat) : State :=
  match i with
  | 0 => load s .x3 (s.readReg64 .x1 + 8)
  | 1 => load s .x2 (s.readReg64 .x1 + 16)
  | 2 => load s .x1 (s.readReg64 .x1)
  | 3 => write s .x4 0
  | 4 => write s .x5 64
  | 5 => write s .x6 (s.readReg64 .x3 >>> (63 : Nat))
  | 6 => write s .x3 (s.readReg64 .x3 + s.readReg64 .x3)
  | 7 => write s .x4 (s.readReg64 .x6 + (s.readReg64 .x4 <<< (1 : Nat)))
  | 8 => ((s.writeReg64 .x6 (s.readReg64 .x4 - s.readReg64 .x1)).setPState
      (compareFlags (s.readReg64 .x4) (s.readReg64 .x1))).advancePC
  | 9 => write s .x4 (if s.pstate.c then s.readReg64 .x6 else s.readReg64 .x4)
  | 10 => ((s.writeReg64 .x5 (s.readReg64 .x5 - 1)).setPState
      (compareFlags (s.readReg64 .x5) 1)).advancePC
  | 11 => if !s.pstate.z then s.setPC (s.pc + (-24)) else s.advancePC
  | 12 => write s .x2 (((s.readReg64 .x2).setWidth 32 + 1#32).setWidth 64)
  | 13 => write s .x5 ((s.mem.read32 (s.readReg64 .x0 + (s.readReg64 .x4 <<< (2 : Nat)))).setWidth 64)
  | 14 => if ((s.readReg64 .x5).setWidth 32).setWidth 64 = 0#64 then s.setPC (s.pc + 20) else s.advancePC
  | 15 => write s .x4 (s.readReg64 .x4 + 1)
  | 16 => (s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 .x1))).advancePC
  | 17 => write s .x4 (if s.pstate.c then 0 else s.readReg64 .x4)
  | 18 => s.setPC (s.pc + (-20))
  | 19 => (s.setMem (s.mem.write32 (s.readReg64 .x0 + (s.readReg64 .x4 <<< (2 : Nat)))
      ((s.readReg64 .x2).setWidth 32))).advancePC
  | 20 => write s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

private theorem fixedLoad (base : Val) (s : State) (dst src : Reg) (offset : Val)
    (noSP : src ≠ .sp) (grant : s.mem.canRead (s.readReg64 src + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset src offset)) s =
      load s dst (s.readReg64 src + offset) := by
  cases src with
  | sp => exact False.elim (noSP rfl)
  | xzr =>
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, load, write]
  | gpr i =>
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, load, write]

theorem subs (base : Val) (s : State) (dst a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS (.gpr dst) (.gpr a) (.gpr b) .LSL 0) s =
      ((s.writeReg64 (.gpr dst) (s.readReg64 (.gpr a) - s.readReg64 (.gpr b))).setPState
        (compareFlags (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  have sub_value (x y : BitVec 64) : (evalAddSub .W64 .SUBS x y none).1 = x - y := by
    change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
    rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  simp only [Program.evalInst, execInstWithSvc, execAddSubShift, State.readReg,
    State.writeReg, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, sub_value]
  rfl

set_option maxRecDepth 5000 in
set_option linter.unusedSimpArgs false in
theorem instruction_effect (base : Val) (i : Fin 22) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s .x3 .x1 8 (by decide) grant
  · exact fixedLoad base s .x2 .x1 16 (by decide) grant
  · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true at grant
    simpa using fixedLoad base s .x1 .x1 0 (by decide) grant
  · rfl
  · rfl
  · rfl
  · change (s.writeReg64 .x3 (AddWithCarry64 (s.readReg64 .x3) (s.readReg64 .x3 <<< (0 : Nat)) false).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  · change (s.writeReg64 .x4 (AddWithCarry64 (s.readReg64 .x6) (s.readReg64 .x4 <<< (1 : Nat)) false).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  · exact subs base s 6 4 1
  · rfl
  · have diff (x y : Val) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
      change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = _
      rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
      rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
      ac_rfl
    change ((s.writeReg64 .x5 (AddWithCarry64 (s.readReg64 .x5) (~~~(1#64)) true).1).setPState
      (compareFlags (s.readReg64 .x5) 1#64)).advancePC = _
    rw [diff]
    rfl
  · rfl
  · simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.readReg, State.readReg32, State.writeReg, State.writeReg32, AddWithCarry32,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_add,
      BitVec.add_comm, stepEffect, write]
  · simp [instructions, program, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      show s.mem.canRead (s.readReg64 .x0 + (s.readReg64 .x4 <<< (2 : Nat))) 4 = true by
        simpa [instructions, permitted, evalAddrMode, extendVal] using grant,
      Memory.readSized, State.writeReg, stepEffect, write]
  · simp [instructions, Program.evalInst, execInstWithSvc, stepEffect, State.readReg, State.readReg32]
  · change (s.writeReg64 .x4 (AddWithCarry64 (s.readReg64 .x4) 1 false).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  · exact ShellSize.ARM64.cmp base s .x4 .x1
  · rfl
  · rfl
  · simp [instructions, program, Program.evalInst, execInstWithSvc, execStr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      show s.mem.canWrite (s.readReg64 .x0 + (s.readReg64 .x4 <<< (2 : Nat))) 4 = true by
        simpa [instructions, permitted, evalAddrMode, extendVal] using grant,
      Memory.writeSized, stepEffect]
  · rfl
  · rfl

end Libp2p.IdxAdd.ARM64
