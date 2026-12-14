import Models.MsProtoPutARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellLayoutARM64Steps

namespace Libp2p.MsProtoPut.ARM64

open Arm64

private abbrev Val := BitVec 64
open Libp2p.VarintLength.ARM64 (compareFlags)

def write (s : State) (r : Reg) (value : Val) : State := (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def stepEffect (s : State) (i : Nat) : State :=
  match i with
  | 0 => load s .x3 (s.readReg64 .x0)
  | 1 => load s .x4 (s.readReg64 .x0 + 8)
  | 2 => write s .x1 (s.readReg64 .x1 + s.readReg64 .x4)
  | 3 => write s .x4 (s.readReg64 .x3 + 1)
  | 4 => (s.setMem (s.mem.write8 (s.readReg64 .x2 + 8) ((s.readReg64 .x4).truncate 8))).advancePC
  | 5 => write s .x5 (s.readReg64 .x2 + 9)
  | 6 => (s.setPState (compareFlags (s.readReg64 .x4) 128)).advancePC
  | 7 => if !s.pstate.c then s.setPC (s.pc + 20) else s.advancePC
  | 8 => write s .x6 1
  | 9 => (s.setMem (s.mem.write8 (s.readReg64 .x5) ((s.readReg64 .x6).truncate 8))).advancePC
  | 10 => write s .x5 (s.readReg64 .x5 + 1)
  | 11 | 12 => write s .x4 (s.readReg64 .x4 + 1)
  | 13 => (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x4))).advancePC
  | 14 => write s .x2 0
  | 15 => (s.setPState (compareFlags (s.readReg64 .x2) (s.readReg64 .x3))).advancePC
  | 16 => if s.pstate.z then s.setPC (s.pc + 20) else s.advancePC
  | 17 => write s .x6 ((s.mem.read8 (s.readReg64 .x1 + s.readReg64 .x2)).zeroExtend 64)
  | 18 => (s.setMem (s.mem.write8 (s.readReg64 .x5 + s.readReg64 .x2)
      ((s.readReg64 .x6).truncate 8))).advancePC
  | 19 => write s .x2 (s.readReg64 .x2 + 1)
  | 20 => s.setPC (s.pc + (-20))
  | 21 => write s .x6 10
  | 22 => (s.setMem (s.mem.write8 (s.readReg64 .x5 + s.readReg64 .x2)
      ((s.readReg64 .x6).truncate 8))).advancePC
  | 23 => write s .x0 0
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

private theorem add (base : Val) (s : State) (dst a b : Reg) :
    (program base).evalInst (.addSubShift .W64 .ADD dst a b .LSL 0) s =
      write s dst (s.readReg64 a + s.readReg64 b) := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 a) (s.readReg64 b <<< (0 : Nat)) false).1).advancePC = _
  simp [write, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

set_option maxRecDepth 5000 in
set_option linter.unusedSimpArgs false in
theorem instruction_effect (base : Val) (i : Fin 25) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true at grant
    simpa using fixedLoad base s .x3 .x0 0 (by decide) grant
  · exact fixedLoad base s .x4 .x0 8 (by decide) grant
  · exact add base s .x1 .x1 .x4
  · exact ShellSize.ARM64.add_imm base s .x4 .x3 1
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · exact ShellSize.ARM64.add_imm base s .x5 .x2 9
  · simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
      State.writeReg, evalAddSub, compareFlags, stepEffect]
    cases s <;> rfl
  · rfl
  · rfl
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · exact ShellSize.ARM64.add_imm base s .x5 .x5 1
  · exact ShellSize.ARM64.add_imm base s .x4 .x4 1
  · exact ShellSize.ARM64.add_imm base s .x4 .x4 1
  · apply ShellSize.ARM64.store base s .x4 .x2 (by decide)
    simpa [instructions, permitted, evalAddrMode] using grant
  · rfl
  · exact ShellSize.ARM64.cmp base s .x2 .x3
  · rfl
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · exact ShellSize.ARM64.add_imm base s .x2 .x2 1
  · rfl
  · rfl
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · rfl
  · rfl

end Libp2p.MsProtoPut.ARM64
