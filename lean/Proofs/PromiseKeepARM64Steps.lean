import Models.PromiseKeepARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellLayoutARM64Steps

namespace Libp2p.PromiseKeep.ARM64

open Arm64

private abbrev Val := BitVec 64
open Libp2p.VarintLength.ARM64 (compareFlags)

def write (s : State) (r : Reg) (value : Val) : State := (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def stepEffect (s : State) (i : Nat) : State :=
  match i with
  | 0 => write s .x3 1024
  | 1 => write s .x4 (-1)
  | 2 => load s .x2 (s.readReg64 .x0)
  | 3 => (s.setPState (compareFlags (s.readReg64 .x3) 0)).advancePC
  | 4 => if s.pstate.z then s.setPC (s.pc + 100) else s.advancePC
  | 5 => load s .x5 (s.readReg64 .x1)
  | 6 => (s.setPState (compareFlags (s.readReg64 .x5) (s.readReg64 .x4))).advancePC
  | 7 => if s.pstate.z then s.setPC (s.pc + 76) else s.advancePC
  | 8 => load s .x5 (s.readReg64 .x1 + 16)
  | 9 => (s.setPState (compareFlags (s.readReg64 .x5) (s.readReg64 .x2))).advancePC
  | 10 => if !s.pstate.z then s.setPC (s.pc + 64) else s.advancePC
  | 11 => write s .x6 0
  | 12 => write s .x7 0
  | 13 => (s.setPState (compareFlags (s.readReg64 .x6) (s.readReg64 .x2))).advancePC
  | 14 => if s.pstate.z then s.setPC (s.pc + 36) else s.advancePC
  | 15 => write s .x8 (s.readReg64 .x0 + s.readReg64 .x6)
  | 16 => write s .x9 (s.readReg64 .x1 + s.readReg64 .x6)
  | 17 => write s .x8 ((s.mem.read8 (s.readReg64 .x8 + 8)).setWidth 64)
  | 18 => write s .x9 ((s.mem.read8 (s.readReg64 .x9 + 24)).setWidth 64)
  | 19 => write s .x8 (s.readReg64 .x8 ^^^ s.readReg64 .x9)
  | 20 => write s .x7 (s.readReg64 .x7 ||| s.readReg64 .x8)
  | 21 => write s .x6 (s.readReg64 .x6 + 1)
  | 22 => s.setPC (s.pc + (-36))
  | 23 => (s.setPState (compareFlags (s.readReg64 .x7) 0)).advancePC
  | 24 => if !s.pstate.z then s.setPC (s.pc + 8) else s.advancePC
  | 25 => (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x4))).advancePC
  | 26 => write s .x1 (s.readReg64 .x1 + 56)
  | 27 => write s .x3 (s.readReg64 .x3 - 1)
  | 28 => s.setPC (s.pc + (-100))
  | 29 => write s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

private theorem sub (a b : Val) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem add (base : Val) (s : State) (dst a b : Reg) :
    (program base).evalInst (.addSubShift .W64 .ADD dst a b .LSL 0) s =
      write s dst (s.readReg64 a + s.readReg64 b) := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 a) (s.readReg64 b <<< (0 : Nat)) false).1).advancePC = _
  simp [write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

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
theorem instruction_effect (base : Val) (i : Fin 31) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true at grant
    simpa using fixedLoad base s .x2 .x0 0 (by decide) grant
  · exact ShellSize.ARM64.cmp base s .x3 .xzr
  · rfl
  · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x1 0 (by decide) grant
  · exact ShellSize.ARM64.cmp base s .x5 .x4
  · rfl
  · change s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x1 16 (by decide) grant
  · exact ShellSize.ARM64.cmp base s .x5 .x2
  · rfl
  · rfl
  · rfl
  · exact ShellSize.ARM64.cmp base s .x6 .x2
  · rfl
  · exact add base s .x8 .x0 .x6
  · exact add base s .x9 .x1 .x6
  · change s.mem.canRead (s.readReg64 .x8 + 8#64) 1 = true at grant
    change (program base).evalInst (.ldr .W32 .B8 false .x8 (.Offset .x8 8)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, State.writeReg, stepEffect, write,
      BitVec.setWidth_setWidth_of_le, grant]
  · change s.mem.canRead (s.readReg64 .x9 + 24#64) 1 = true at grant
    change (program base).evalInst (.ldr .W32 .B8 false .x9 (.Offset .x9 24)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, State.writeReg, stepEffect, write,
      BitVec.setWidth_setWidth_of_le, grant]
  · change write s .x8 (s.readReg64 .x8 ^^^ (s.readReg64 .x9 <<< (0 : Nat))) = _
    rw [BitVec.shiftLeft_zero]
    rfl
  · change write s .x7 (s.readReg64 .x7 ||| (s.readReg64 .x8 <<< (0 : Nat))) = _
    rw [BitVec.shiftLeft_zero]
    rfl
  · exact ShellSize.ARM64.add_imm base s .x6 .x6 1
  · rfl
  · exact ShellSize.ARM64.cmp base s .x7 .xzr
  · rfl
  · apply ShellSize.ARM64.store base s .x4 .x1 (by decide)
    simpa [instructions, permitted, evalAddrMode] using grant
  · exact ShellSize.ARM64.add_imm base s .x1 .x1 56
  · change write s .x3 (AddWithCarry64 (s.readReg64 .x3) (~~~(1#64)) true).1 = _
    rw [sub]
    rfl
  · rfl
  · rfl
  · rfl

end Libp2p.PromiseKeep.ARM64
