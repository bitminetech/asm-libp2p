import Models.PeerOtherARM64
import Proofs.ShellSizeARM64Steps
import Proofs.ShellAddressARM64Steps

namespace Libp2p.PeerOther.ARM64

open Arm64

private abbrev Val := BitVec 64
open Libp2p.VarintLength.ARM64 (compareFlags)

abbrev permitted (s : State) : Instr → Prop
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .ldp .W64 false _ _ mode =>
    let addr := (evalAddrMode s mode).1
    s.mem.canRead addr 8 = true ∧ s.mem.canRead (addr + 8) 8 = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

def write (s : State) (r : Reg) (value : Val) : State := (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def stepEffect (s : State) (i : Nat) : State :=
  match i with
  | 0 => load s .x3 (s.readReg64 .x0 + 1296)
  | 1 => load s .x4 (s.readReg64 .x0 + 1304)
  | 2 =>
    let query := s.readReg64 .x1
    ((s.writeReg64 .x5 (s.mem.read64 query)).writeReg64 .x6 (s.mem.read64 (query + 8))).advancePC
  | 3 => if s.readReg64 .x4 = 0#64 then s.setPC (s.pc + 56) else s.advancePC
  | 4 => (s.setPState (compareFlags (s.readReg64 .x3) (s.readReg64 .x6))).advancePC
  | 5 => if s.pstate.z then s.setPC (s.pc + 36) else s.advancePC
  | 6 => write s .x7 (s.readReg64 .x0 + s.readReg64 .x3)
  | 7 => write s .x8 ((s.mem.read32 (s.readReg64 .x7 + 4)).setWidth 64)
  | 8 => (s.setPState (ShellAddress.ARM64.compare32 ((s.readReg64 .x8).setWidth 32) 6)).advancePC
  | 9 => if !s.pstate.z then s.setPC (s.pc + 20) else s.advancePC
  | 10 => load s .x8 (s.readReg64 .x7 + 16)
  | 11 => (s.setPState (compareFlags (s.readReg64 .x8) (s.readReg64 .x5))).advancePC
  | 12 => if !s.pstate.z then s.setPC (s.pc + 8) else s.advancePC
  | 13 => s.setPC (s.pc + 20)
  | 14 => write s .x3 (s.readReg64 .x3 + 1680)
  | 15 => write s .x4 (s.readReg64 .x4 - 1)
  | 16 => s.setPC (s.pc + (-52))
  | 17 => write s .x3 0
  | 18 => (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x3))).advancePC
  | 19 => write s .x0 0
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
theorem instruction_effect (base : Val) (i : Fin 21) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s .x3 .x0 1296 (by decide) grant
  · exact fixedLoad base s .x4 .x0 1304 (by decide) grant
  · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true ∧
        s.mem.canRead ((s.readReg64 .x1 + 0#64) + 8#64) 8 = true at grant
    rw [BitVec.add_zero] at grant
    rcases grant with ⟨first, second⟩
    change (program base).evalInst (.ldp .W64 false .x5 .x6 (.Offset .x1 0)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, first, second, Memory.readSized,
      State.writeReg, stepEffect]
  · exact ShellSize.ARM64.branch_zero base s .x4 56
  · exact ShellSize.ARM64.cmp base s .x3 .x6
  · rfl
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
  · rfl
  · change (s.writeReg64 .x3 (AddWithCarry64 (s.readReg64 .x3) 1680 false).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  · change (s.writeReg64 .x4 (AddWithCarry64 (s.readReg64 .x4) (~~~(1#64)) true).1).advancePC = _
    simp [stepEffect, write, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg,
      BitVec.neg_eq_not_add, BitVec.add_assoc, BitVec.add_comm]
    rw [← BitVec.add_assoc]
    rfl
  · rfl
  · rfl
  · apply ShellSize.ARM64.store base s .x3 .x2 (by decide)
    change s.mem.canWrite (s.readReg64 .x2 + 0#64) 8 = true at grant
    simpa using grant
  · rfl
  · rfl

end Libp2p.PeerOther.ARM64
