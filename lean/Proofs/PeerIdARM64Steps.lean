import Models.PeerIdARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellLayoutARM64Steps

namespace Libp2p.PeerId.ARM64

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
  | 3 => (s.setMem (s.mem.write8 (s.readReg64 .x2 + 8) ((s.readReg64 .xzr).truncate 8))).advancePC
  | 4 => write s .x4 (s.readReg64 .x3 + 4)
  | 5 => (s.setMem (s.mem.write8 (s.readReg64 .x2 + 9) ((s.readReg64 .x4).truncate 8))).advancePC
  | 6 => write s .x6 8
  | 7 => (s.setMem (s.mem.write8 (s.readReg64 .x2 + 10) ((s.readReg64 .x6).truncate 8))).advancePC
  | 8 => write s .x4 (s.readReg64 .x3 - 31)
  | 9 => (s.setMem (s.mem.write8 (s.readReg64 .x2 + 11) ((s.readReg64 .x4).truncate 8))).advancePC
  | 10 => write s .x6 18
  | 11 => (s.setMem (s.mem.write8 (s.readReg64 .x2 + 12) ((s.readReg64 .x6).truncate 8))).advancePC
  | 12 => (s.setMem (s.mem.write8 (s.readReg64 .x2 + 13) ((s.readReg64 .x3).truncate 8))).advancePC
  | 13 => write s .x4 (s.readReg64 .x3 + 6)
  | 14 => (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x4))).advancePC
  | 15 => write s .x5 (s.readReg64 .x2 + 14)
  | 16 => write s .x2 0
  | 17 => (s.setPState (compareFlags (s.readReg64 .x2) (s.readReg64 .x3))).advancePC
  | 18 => if s.pstate.z then s.setPC (s.pc + 20) else s.advancePC
  | 19 => write s .x6 ((s.mem.read8 (s.readReg64 .x1 + s.readReg64 .x2)).zeroExtend 64)
  | 20 => (s.setMem (s.mem.write8 (s.readReg64 .x5 + s.readReg64 .x2)
      ((s.readReg64 .x6).truncate 8))).advancePC
  | 21 => write s .x2 (s.readReg64 .x2 + 1)
  | 22 => s.setPC (s.pc + (-20))
  | 23 => write s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

private theorem sub (a b : Val) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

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
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · exact ShellSize.ARM64.add_imm base s .x4 .x3 4
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · rfl
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · change (s.writeReg64 .x4 (AddWithCarry64 (s.readReg64 .x3) (~~~(31 : Val)) true).1).advancePC = _
    rw [sub]
    rfl
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · rfl
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · simp [instructions, permitted, evalAddrMode, extendVal, MemWidth.bytes] at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal,
      Memory.readSized, Memory.writeSized, State.writeReg, stepEffect, write, MemWidth.bytes, grant]
  · exact ShellSize.ARM64.add_imm base s .x4 .x3 6
  · apply ShellSize.ARM64.store base s .x4 .x2 (by decide)
    simpa [instructions, permitted, evalAddrMode] using grant
  · exact ShellSize.ARM64.add_imm base s .x5 .x2 14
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
  · rfl

end Libp2p.PeerId.ARM64
