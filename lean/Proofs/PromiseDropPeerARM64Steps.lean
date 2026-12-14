import Models.PromiseDropPeerARM64
import Proofs.SeenDeliveredARM64Steps

namespace Libp2p.PromiseDropPeer.ARM64

open Arm64
open Libp2p.SeenDelivered.ARM64 (permitted load write)

open Libp2p.VarintLength.ARM64 (compareFlags)

def stepEffect (s : State) : Nat → State
  | 0 => load s .x5 (s.readReg64 .x1)
  | 1 => load s .x1 (s.readReg64 .x0 + 1440)
  | 2 => write s .x1 (s.readReg64 .x0 + s.readReg64 .x1)
  | 3 => write s .x2 1024
  | 4 => write s .x3 vacant
  | 5 => if s.readReg64 .x2 = 0#64 then s.setPC (s.pc + 32) else s.advancePC
  | 6 => load s .x4 (s.readReg64 .x1)
  | 7 => (s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 .x5))).advancePC
  | 8 => if !s.pstate.z then s.setPC (s.pc + 8) else s.advancePC
  | 9 => (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x3))).advancePC
  | 10 => write s .x1 (s.readReg64 .x1 + 56)
  | 11 => write s .x2 (s.readReg64 .x2 - 1)
  | 12 => s.setPC (s.pc + (-28))
  | 13 => write s .x0 0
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

set_option maxRecDepth 5000 in
set_option linter.unusedSimpArgs false in
theorem instruction_effect (base : Word) (i : Fin 15) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [stepEffect] using fixedLoad base s .x5 .x1 0 (by decide) grant
  · exact fixedLoad base s .x1 .x0 1440 (by decide) grant
  · exact addShiftZero base s .x1 .x0 .x1
  · rfl
  · rfl
  · exact ShellSize.ARM64.branch_zero base s .x2 32
  · simpa [stepEffect] using fixedLoad base s .x4 .x1 0 (by decide) grant
  · exact ShellSize.ARM64.cmp base s .x4 .x5
  · rfl
  · apply ShellSize.ARM64.store base s .x3 .x1 (by decide)
    change s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true at grant
    simpa using grant
  · change (s.writeReg64 .x1 (AddWithCarry64 (s.readReg64 .x1) 56 false).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  · change (s.writeReg64 .x2 (AddWithCarry64 (s.readReg64 .x2) (~~~(1#64)) true).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg,
      BitVec.neg_eq_not_add, BitVec.add_assoc, BitVec.add_comm]
    rw [← BitVec.add_assoc]
    rfl
  · rfl
  · rfl
  · rfl

end Libp2p.PromiseDropPeer.ARM64
