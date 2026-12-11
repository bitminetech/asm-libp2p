import Models.PeerConnsARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellAddressARM64Steps

namespace Libp2p.PeerConns.ARM64

open Arm64

private abbrev Val := BitVec 64
open Libp2p.VarintLength.ARM64 (compareFlags)

def write (s : State) (r : Reg) (value : Val) : State := (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def stepEffect (s : State) (i : Nat) : State :=
  match i with
  | 0 => load s .x3 (s.readReg64 .x0 + 1296)
  | 1 => load s .x4 (s.readReg64 .x0 + 1304)
  | 2 => load s .x5 (s.readReg64 .x1)
  | 3 => write s .x6 0
  | 4 => if s.readReg64 .x4 = 0#64 then s.setPC (s.pc + 48) else s.advancePC
  | 5 => write s .x7 (s.readReg64 .x0 + s.readReg64 .x3)
  | 6 => write s .x8 ((s.mem.read32 (s.readReg64 .x7 + 4)).setWidth 64)
  | 7 => (s.setPState (ShellAddress.ARM64.compare32 ((s.readReg64 .x8).setWidth 32) 6)).advancePC
  | 8 => if !s.pstate.z then s.setPC (s.pc + 20) else s.advancePC
  | 9 => load s .x8 (s.readReg64 .x7 + 16)
  | 10 => (s.setPState (compareFlags (s.readReg64 .x8) (s.readReg64 .x5))).advancePC
  | 11 => if !s.pstate.z then s.setPC (s.pc + 8) else s.advancePC
  | 12 => write s .x6 (s.readReg64 .x6 + 1)
  | 13 => write s .x3 (s.readReg64 .x3 + 1680)
  | 14 => write s .x4 (s.readReg64 .x4 - 1)
  | 15 => s.setPC (s.pc + (-44))
  | 16 => (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x6))).advancePC
  | 17 => write s .x0 0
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
theorem instruction_effect (base : Val) (i : Fin 19) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s .x3 .x0 1296 (by decide) grant
  · exact fixedLoad base s .x4 .x0 1304 (by decide) grant
  · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x1 0 (by decide) grant
  · rfl
  · exact ShellSize.ARM64.branch_zero base s .x4 48
  · change (s.writeReg64 .x7 (AddWithCarry64 (s.readReg64 .x0) (s.readReg64 .x3 <<< (0 : Nat)) false).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  · change s.mem.canRead (s.readReg64 .x7 + 4#64) 4 = true at grant
    change (program base).evalInst (.ldr .W32 .W32 false .x8 (.Offset .x7 4)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg,
      State.writeReg32, State.writeReg64, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      stepEffect, write]
  · exact ShellAddress.ARM64.cmpImmediate (program base) s .x8 6
  · rfl
  · exact fixedLoad base s .x8 .x7 16 (by decide) grant
  · exact ShellSize.ARM64.cmp base s .x8 .x5
  · rfl
  · change (s.writeReg64 .x6 (AddWithCarry64 (s.readReg64 .x6) 1 false).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  · change (s.writeReg64 .x3 (AddWithCarry64 (s.readReg64 .x3) 1680 false).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  · change (s.writeReg64 .x4 (AddWithCarry64 (s.readReg64 .x4) (~~~(1#64)) true).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg,
      BitVec.neg_eq_not_add, BitVec.add_assoc, BitVec.add_comm]
    rw [← BitVec.add_assoc]
    rfl
  · rfl
  · apply ShellSize.ARM64.store base s .x6 .x2 (by decide)
    change s.mem.canWrite (s.readReg64 .x2 + 0#64) 8 = true at grant
    simpa using grant
  · rfl
  · rfl

end Libp2p.PeerConns.ARM64
