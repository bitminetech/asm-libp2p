import Models.SeenDeliveredARM64Contract
import Proofs.ShellSizeARM64Steps

namespace Libp2p.SeenDelivered.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)

private abbrev Val := BitVec 64

def write (s : State) (r : Reg) (value : Val) : State :=
  (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def halfword (s : State) : BitVec 16 :=
  s.mem.read16 (s.readReg64 .x1)

def stepEffect (s : State) : Nat → State
  | 0 => load s .x3 (s.readReg64 .x0 + 8)
  | 1 => load s .x4 (s.readReg64 .x0)
  | 2 => if s.readReg64 .x3 = 0 then s.setPC (s.pc + 36) else s.advancePC
  | 3 =>
    ((s.writeReg64 .x1 (s.readReg64 .x1 + 2)).writeReg64 .x5
      (halfword s |>.zeroExtend 64)).advancePC
  | 4 => (s.setPState (compareFlags (s.readReg64 .x5) (s.readReg64 .x4))).advancePC
  | 5 => if s.pstate.z then s.setPC (s.pc + 12) else s.advancePC
  | 6 => write s .x3 (s.readReg64 .x3 - 1)
  | 7 => s.setPC (s.pc + (-20))
  | 8 => write s .x5 1
  | 9 => (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x5))).advancePC
  | 10 => s.setPC (s.pc + 8)
  | 11 => (s.setMem (s.mem.write64 (s.readReg64 .x2) 0)).advancePC
  | 12 => write s .x0 0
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

set_option maxRecDepth 5000 in
set_option linter.unusedSimpArgs false in
theorem instruction_effect (base : Val) (i : Fin 14) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact fixedLoad base s .x3 .x0 8 (by decide) grant
  · simpa [stepEffect] using fixedLoad base s .x4 .x0 0 (by decide) grant
  · exact ShellSize.ARM64.branch_zero base s .x3 36
  · change s.mem.canRead (s.readReg64 .x1) 2 = true at grant
    change (program base).evalInst (.ldr .W32 .H16 false .x5 (.PostIndex .x1 2)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized,
      State.writeReg, State.writeReg32, State.writeReg64, BitVec.setWidth_setWidth_of_le,
      Reg.x1, Reg.x5, stepEffect, halfword]
  · exact ShellSize.ARM64.cmp base s .x5 .x4
  · rfl
  · change (s.writeReg64 .x3 (AddWithCarry64 (s.readReg64 .x3) (~~~(1#64)) true).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg,
      BitVec.neg_eq_not_add, BitVec.add_assoc, BitVec.add_comm]
    rw [← BitVec.add_assoc]
    rfl
  · rfl
  · rfl
  · apply ShellSize.ARM64.store base s .x5 .x2 (by decide)
    change s.mem.canWrite (s.readReg64 .x2 + 0#64) 8 = true at grant
    simpa using grant
  · rfl
  · apply ShellSize.ARM64.store base s .xzr .x2 (by decide)
    change s.mem.canWrite (s.readReg64 .x2 + 0#64) 8 = true at grant
    simpa using grant
  · rfl
  · rfl

end Libp2p.SeenDelivered.ARM64
