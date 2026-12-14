import Requirements.MuxRstARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.MuxRst.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
set_option linter.unusedSimpArgs false

def write (s : State) (r : Reg) (v : Addr) : State :=
  (s.writeReg64 r v).advancePC

def slotOperand (s : State) : Addr :=
  s.readReg64 x3 + (s.readReg64 x2 <<< (2 : Nat))

def effect (i : Fin 10) (s : State) : State :=
  match i.val with
  | 0 => write s x2 (s.mem.read64 (s.readReg64 .x0))
  | 1 => (s.setPState (compareFlags (s.readReg64 x2) 6)).advancePC
  | 2 => if s.pstate.c then s.setPC (s.pc + 24) else s.advancePC
  | 3 => write s x1 ((s.mem.read32 (s.readReg64 x1)).setWidth 64)
  | 4 => write s x3 (s.readReg64 .x0 + 8)
  | 5 => (s.setMem (s.mem.write32 (slotOperand s) ((s.readReg64 x1).setWidth 32))).advancePC
  | 6 => write s x2 (s.readReg64 x2 + 1)
  | 7 => (s.setMem (s.mem.write64 (s.readReg64 .x0) (s.readReg64 x2))).advancePC
  | 8 => write s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

private theorem add (a b : Addr) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
theorem instruction_effect (base : Addr) (i : Fin 10) (s : State)
    (grant : accessGranted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [instructions, program, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      show s.mem.canRead (s.readReg64 .x0) 8 = true by simpa [instructions, accessGranted, evalAddrMode] using grant,
      Memory.readSized, State.writeReg, effect, write]
  · rfl
  · rfl
  · simp [instructions, program, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      show s.mem.canRead (s.readReg64 x1) 4 = true by simpa [instructions, accessGranted, evalAddrMode] using grant,
      Memory.readSized, State.writeReg, effect, write]
  · change write s x3 (AddWithCarry64 (s.readReg64 .x0) 8 false).1 = _
    rw [add]
    rfl
  · simp [instructions, program, Program.evalInst, execInstWithSvc, execStr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      show s.mem.canWrite (s.readReg64 x3 + (s.readReg64 x2 <<< (2 : Nat))) 4 = true by
        simpa [instructions, accessGranted, evalAddrMode, extendVal, slotOperand] using grant,
      Memory.writeSized, effect, slotOperand]
  · change write s x2 (AddWithCarry64 (s.readReg64 x2) 1 false).1 = _
    rw [add]
    rfl
  · simp [instructions, program, Program.evalInst, execInstWithSvc, execStr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      show s.mem.canWrite (s.readReg64 .x0) 8 = true by
        simpa [instructions, accessGranted, evalAddrMode] using grant,
      Memory.writeSized, effect]
  · rfl
  · rfl

end Libp2p.MuxRst.ARM64
