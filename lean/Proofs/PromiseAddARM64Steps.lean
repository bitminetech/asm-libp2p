import Models.PromiseAddARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellLayoutARM64Steps

namespace Libp2p.PromiseAdd.ARM64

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
  | 2 => (s.setPState (compareFlags (s.readReg64 .x3) 0)).advancePC
  | 3 => if s.pstate.z then s.setPC (s.pc + 92) else s.advancePC
  | 4 => load s .x5 (s.readReg64 .x1)
  | 5 => (s.setPState (compareFlags (s.readReg64 .x5) (s.readReg64 .x4))).advancePC
  | 6 => if s.pstate.z then s.setPC (s.pc + 16) else s.advancePC
  | 7 => write s .x1 (s.readReg64 .x1 + 56)
  | 8 => write s .x3 (s.readReg64 .x3 - 1)
  | 9 => s.setPC (s.pc + (-28))
  | 10 => load s .x5 (s.readReg64 .x0)
  | 11 => (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x5))).advancePC
  | 12 => load s .x5 ((s.readReg64 .x0) + 8)
  | 13 => load s .x6 ((s.readReg64 .x0) + 56)
  | 14 => write s .x5 (s.readReg64 .x5 + s.readReg64 .x6)
  | 15 => (s.setMem (s.mem.write64 ((s.readReg64 .x1) + 8) (s.readReg64 .x5))).advancePC
  | 16 => load s .x5 ((s.readReg64 .x0) + 16)
  | 17 => (s.setMem (s.mem.write64 ((s.readReg64 .x1) + 16) (s.readReg64 .x5))).advancePC
  | 18 => load s .x5 ((s.readReg64 .x0) + 24)
  | 19 => (s.setMem (s.mem.write64 ((s.readReg64 .x1) + 24) (s.readReg64 .x5))).advancePC
  | 20 => load s .x5 ((s.readReg64 .x0) + 32)
  | 21 => (s.setMem (s.mem.write64 ((s.readReg64 .x1) + 32) (s.readReg64 .x5))).advancePC
  | 22 => load s .x5 ((s.readReg64 .x0) + 40)
  | 23 => (s.setMem (s.mem.write64 ((s.readReg64 .x1) + 40) (s.readReg64 .x5))).advancePC
  | 24 => load s .x5 ((s.readReg64 .x0) + 48)
  | 25 => (s.setMem (s.mem.write64 ((s.readReg64 .x1) + 48) (s.readReg64 .x5))).advancePC
  | 26 => write s .x0 0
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
theorem instruction_effect (base : Val) (i : Fin 28) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact ShellSize.ARM64.cmp base s .x3 .xzr
  · rfl
  · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x1 0 (by decide) grant
  · exact ShellSize.ARM64.cmp base s .x5 .x4
  · rfl
  · exact ShellSize.ARM64.add_imm base s .x1 .x1 56
  · change write s .x3 (AddWithCarry64 (s.readReg64 .x3) (~~~(1#64)) true).1 = _
    rw [sub]
    rfl
  · rfl
  · change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x0 0 (by decide) grant
  · apply ShellSize.ARM64.store base s .x5 .x1 (by decide)
    simpa [instructions, permitted, evalAddrMode] using grant
  · change s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x0 8 (by decide) grant
  · change s.mem.canRead (s.readReg64 .x0 + 56#64) 8 = true at grant
    simpa using fixedLoad base s .x6 .x0 56 (by decide) grant
  · exact add base s .x5 .x5 .x6
  · change s.mem.canWrite (s.readReg64 .x1 + 8#64) 8 = true at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.writeSized, stepEffect, MemWidth.bytes, grant]
  · change s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x0 16 (by decide) grant
  · change s.mem.canWrite (s.readReg64 .x1 + 16#64) 8 = true at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.writeSized, stepEffect, MemWidth.bytes, grant]
  · change s.mem.canRead (s.readReg64 .x0 + 24#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x0 24 (by decide) grant
  · change s.mem.canWrite (s.readReg64 .x1 + 24#64) 8 = true at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.writeSized, stepEffect, MemWidth.bytes, grant]
  · change s.mem.canRead (s.readReg64 .x0 + 32#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x0 32 (by decide) grant
  · change s.mem.canWrite (s.readReg64 .x1 + 32#64) 8 = true at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.writeSized, stepEffect, MemWidth.bytes, grant]
  · change s.mem.canRead (s.readReg64 .x0 + 40#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x0 40 (by decide) grant
  · change s.mem.canWrite (s.readReg64 .x1 + 40#64) 8 = true at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.writeSized, stepEffect, MemWidth.bytes, grant]
  · change s.mem.canRead (s.readReg64 .x0 + 48#64) 8 = true at grant
    simpa using fixedLoad base s .x5 .x0 48 (by decide) grant
  · change s.mem.canWrite (s.readReg64 .x1 + 48#64) 8 = true at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.writeSized, stepEffect, MemWidth.bytes, grant]
  · rfl
  · rfl

end Libp2p.PromiseAdd.ARM64
