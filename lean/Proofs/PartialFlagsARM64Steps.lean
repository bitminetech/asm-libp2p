import Models.PartialFlagsARM64
import Proofs.SeenDeliveredARM64Steps

namespace Libp2p.PartialFlags.ARM64

open Arm64
open Libp2p.SeenDelivered.ARM64 (permitted load write)

def tstFlags (word : Word) : PState :=
  let result := word &&& 64#64
  ⟨result.getMsbD 0, result == 0, false, false⟩

def stepEffect (s : State) : Nat → State
  | 0 => load s .x3 (s.readReg64 .x0 + 1216)
  | 1 => if s.readReg64 .x3 = 0#64 then s.setPC (s.pc + 76) else s.advancePC
  | 2 => load s .x3 (s.readReg64 .x1)
  | 3 => load s .x4 (s.readReg64 .x0 + 1328)
  | 4 => write s .x4 (s.readReg64 .x0 + s.readReg64 .x4)
  | 5 => write s .x5 184
  | 6 => write s .x4 (s.readReg64 .x4 + s.readReg64 .x3 * s.readReg64 .x5)
  | 7 => load s .x4 (s.readReg64 .x4 + 72)
  | 8 => (s.setPState (tstFlags (s.readReg64 .x4))).advancePC
  | 9 => if s.pstate.z then s.setPC (s.pc + 44) else s.advancePC
  | 10 => load s .x4 (s.readReg64 .x0 + 1352)
  | 11 => load s .x5 (s.readReg64 .x1 + 8)
  | 12 => write s .x3 (s.readReg64 .x5 + s.readReg64 .x3 * s.readReg64 .x4)
  | 13 => load s .x4 (s.readReg64 .x0 + 1360)
  | 14 => write s .x4 (s.readReg64 .x0 + s.readReg64 .x4)
  | 15 => write s .x5 64
  | 16 => write s .x3 (s.readReg64 .x4 + s.readReg64 .x3 * s.readReg64 .x5)
  | 17 => load s .x3 (s.readReg64 .x3)
  | 18 => write s .x3 (evalBitfield .W64 .UBFM (s.readReg64 .x3) (s.readReg64 .x3) 3 4)
  | 19 => s.setPC (s.pc + 8)
  | 20 => write s .x3 0
  | 21 => (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x3))).advancePC
  | 22 => write s .x0 0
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
theorem instruction_effect (base : Word) (i : Fin 24) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s .x3 .x0 1216 (by decide) grant
  · exact ShellSize.ARM64.branch_zero base s .x3 76
  · simpa [stepEffect] using fixedLoad base s .x3 .x1 0 (by decide) grant
  · exact fixedLoad base s .x4 .x0 1328 (by decide) grant
  · exact addShiftZero base s .x4 .x0 .x4
  · rfl
  · rfl
  · exact fixedLoad base s .x4 .x4 72 (by decide) grant
  · rfl
  · rfl
  · exact fixedLoad base s .x4 .x0 1352 (by decide) grant
  · exact fixedLoad base s .x5 .x1 8 (by decide) grant
  · rfl
  · exact fixedLoad base s .x4 .x0 1360 (by decide) grant
  · exact addShiftZero base s .x4 .x0 .x4
  · rfl
  · rfl
  · simpa [stepEffect] using fixedLoad base s .x3 .x3 0 (by decide) grant
  · rfl
  · rfl
  · rfl
  · apply ShellSize.ARM64.store base s .x3 .x2 (by decide)
    change s.mem.canWrite (s.readReg64 .x2 + 0#64) 8 = true at grant
    simpa using grant
  · rfl
  · rfl

end Libp2p.PartialFlags.ARM64
