import Requirements.NoiseOutARM64
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.NoiseOut.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)

abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4
abbrev x5 : Reg := .gpr 5
def write (s : State) (reg : Reg) (value : Word) : State :=
  (s.writeReg64 reg value).advancePC

def load (s : State) (reg : Reg) (address : Word) : State :=
  write s reg (s.mem.read64 address)

def tstFlags (value : Word) : PState :=
  let masked := value &&& 64#64
  ⟨masked.getMsbD 0, masked == 0, false, false⟩

def stepEffect (s : State) : Nat → State
  | 0 => load s x3 (s.readReg64 .x0 + 152)
  | 1 => load s x4 (s.readReg64 .x1)
  | 2 => write s x5 768
  | 3 => write s x5 (s.readReg64 x5 - s.readReg64 x3)
  | 4 => (s.setPState (compareFlags (s.readReg64 x4) (s.readReg64 x5))).advancePC
  | 5 => if s.pstate.c && !s.pstate.z then s.setPC (s.pc + 40) else s.advancePC
  | 6 => write s x4 (s.readReg64 x3 + s.readReg64 x4)
  | 7 => (s.setMem (s.mem.write64 (s.readReg64 .x0 + 152) (s.readReg64 x4))).advancePC
  | 8 => load s x5 (s.readReg64 .x0 + 8)
  | 9 => (s.setPState (tstFlags (s.readReg64 x5))).advancePC
  | 10 => if !s.pstate.z then s.setPC (s.pc + 8) else s.advancePC
  | 11 => (s.setMem (s.mem.write64 (s.readReg64 .x0 + 1624) (s.readReg64 x4))).advancePC
  | 12 => (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 x3))).advancePC
  | 13 => write s .x0 0
  | 15 => write s .x0 1
  | _ => s.setPC (s.readReg64 .lr)

private theorem fixedLoad (base : Word) (s : State) (dst src : Reg) (displacement : Word)
    (noSP : src ≠ .sp) (grant : s.mem.canRead (s.readReg64 src + displacement) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset src displacement)) s =
      load s dst (s.readReg64 src + displacement) := by
  cases src with
  | sp => exact False.elim (noSP rfl)
  | xzr =>
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, load, write]
  | gpr i =>
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, load, write]

private theorem addShiftZero (base : Word) (s : State) (dst src1 src2 : Reg) :
    (program base).evalInst (.addSubShift .W64 .ADD dst src1 src2 .LSL 0) s =
      write s dst (s.readReg64 src1 + s.readReg64 src2) := by
  change (s.writeReg64 dst (evalAddSub .W64 .ADD (s.readReg64 src1)
    (s.readReg64 src2 <<< 0) none).1).advancePC = _
  rw [BitVec.shiftLeft_zero]
  change (s.writeReg64 dst ((0#65 + ((s.readReg64 src2).setWidth 65 +
    (s.readReg64 src1).setWidth 65)).setWidth 64)).advancePC = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm, write]

private theorem sub_value (x y : Word) : (evalAddSub .W64 .SUBS x y none).1 = x - y := by
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
  rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

theorem compare_z (x y : Word) : (compareFlags x y).z = (x == y) := by
  change ((evalAddSub .W64 .SUBS x y none).1 == 0#64) = _
  rw [sub_value]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem subtract (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUB x5 x5 x3 .LSL 0) s = stepEffect s 3 := by
  change (s.writeReg64 x5 (evalAddSub .W64 .SUB (s.readReg64 x5)
    (s.readReg64 x3 <<< 0) none).1).advancePC = _
  rw [BitVec.shiftLeft_zero]
  exact congrArg (fun v => (s.writeReg64 x5 v).advancePC)
    (sub_value (s.readReg64 x5) (s.readReg64 x3))

private theorem fixedStore (base : Word) (s : State) (dst src : Reg) (off : Word)
    (noSP : src ≠ .sp) (allowed : s.mem.canWrite (s.readReg64 src + off) 8 = true) :
    (program base).evalInst (.str .X64 dst (.Offset src off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 src + off) (s.readReg64 dst))).advancePC := by
  cases src with
  | sp => exact False.elim (noSP rfl)
  | xzr =>
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.writeSized, allowed]
  | gpr _ =>
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.writeSized, allowed]

set_option maxRecDepth 5000 in
set_option linter.unusedSimpArgs false in
theorem instruction_effect (base : Word) (i : Fin 17) (s : State)
    (allowed : grant s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s x3 .x0 152 (by decide) allowed
  · simpa [stepEffect] using fixedLoad base s x4 .x1 0 (by decide) allowed
  · rfl
  · exact subtract base s
  · change (s.setPState (compareFlags (s.readReg64 x4) (s.readReg64 x5 <<< 0))).advancePC = _
    rw [BitVec.shiftLeft_zero]
    rfl
  · rfl
  · exact addShiftZero base s x4 x3 x4
  · exact fixedStore base s x4 .x0 152 (by decide) allowed
  · exact fixedLoad base s x5 .x0 8 (by decide) allowed
  · rfl
  · rfl
  · exact fixedStore base s x4 .x0 1624 (by decide) allowed
  · simpa [stepEffect] using fixedStore base s x3 .x2 0 (by decide) allowed
  · rfl
  · rfl
  · rfl
  · rfl

end Libp2p.NoiseOut.ARM64
