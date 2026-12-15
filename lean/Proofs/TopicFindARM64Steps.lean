import Models.TopicFindARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellLayoutARM64Steps

namespace Libp2p.TopicFind.ARM64

open Arm64

private abbrev Val := BitVec 64
open Libp2p.VarintLength.ARM64 (compareFlags)

def write (s : State) (r : Reg) (value : Val) : State := (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def stepEffect (s : State) (i : Nat) : State :=
  match i with
  | 0 => load s .x3 (s.readReg64 .x0 + 1344)
  | 1 => write s .x3 (s.readReg64 .x0 + s.readReg64 .x3)
  | 2 => load s .x4 (s.readReg64 .x0 + 1352)
  | 3 => load s .x5 (s.readReg64 .x1)
  | 4 => write s .x5 (s.readReg64 .x5 + 8)
  | 5 => write s .x6 (s.readReg64 .x1 + 8)
  | 6 => write s .x7 0
  | 7 => (s.setPState (compareFlags (s.readReg64 .x7) (s.readReg64 .x4))).advancePC
  | 8 => if s.pstate.z then s.setPC (s.pc + 84) else s.advancePC
  | 9 => load s .x8 (s.readReg64 .x3 + 16)
  | 10 => load s .x9 (s.readReg64 .x3)
  | 11 => write s .x8 (s.readReg64 .x8 + 8)
  | 12 => write s .x8 (s.readReg64 .x8 * s.readReg64 .x9)
  | 13 => (s.setPState (compareFlags (s.readReg64 .x8) (s.readReg64 .x5))).advancePC
  | 14 => if !s.pstate.z then s.setPC (s.pc + 48) else s.advancePC
  | 15 => write s .x9 0
  | 16 => (s.setPState (compareFlags (s.readReg64 .x9) (s.readReg64 .x5))).advancePC
  | 17 => if s.pstate.z then s.setPC (s.pc + 52) else s.advancePC
  | 18 => write s .x10 (s.readReg64 .x6 + s.readReg64 .x9)
  | 19 => write s .x11 (s.readReg64 .x3 + s.readReg64 .x9)
  | 20 => write s .x10 ((s.mem.read8 (s.readReg64 .x10)).setWidth 64)
  | 21 => write s .x11 ((s.mem.read8 (s.readReg64 .x11 + 24)).setWidth 64)
  | 22 => (s.setPState (compareFlags (s.readReg64 .x10) (s.readReg64 .x11))).advancePC
  | 23 => if !s.pstate.z then s.setPC (s.pc + 12) else s.advancePC
  | 24 => write s .x9 (s.readReg64 .x9 + 1)
  | 25 => s.setPC (s.pc + (-36))
  | 26 => write s .x3 (s.readReg64 .x3 + 456)
  | 27 => write s .x7 (s.readReg64 .x7 + 1)
  | 28 => s.setPC (s.pc + (-84))
  | 29 => write s .x7 sentinel
  | 30 => (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x7))).advancePC
  | 31 => write s .x0 0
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
theorem instruction_effect (base : Val) (i : Fin 33) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s .x3 .x0 1344 (by decide) grant
  · exact add base s .x3 .x0 .x3
  · exact fixedLoad base s .x4 .x0 1352 (by decide) grant
  · have h := fixedLoad base s .x5 .x1 0 (by decide) grant
    simpa using h
  · exact ShellSize.ARM64.add_imm base s .x5 .x5 8
  · exact ShellSize.ARM64.add_imm base s .x6 .x1 8
  · rfl
  · exact ShellSize.ARM64.cmp base s .x7 .x4
  · rfl
  · exact fixedLoad base s .x8 .x3 16 (by decide) grant
  · have h := fixedLoad base s .x9 .x3 0 (by decide) grant
    simpa using h
  · exact ShellSize.ARM64.add_imm base s .x8 .x8 8
  · have h := ShellSize.ARM64.madd base s .x8 .x8 .x9 .xzr
    rw [show s.readReg64 .xzr = 0#64 from rfl,BitVec.zero_add] at h
    exact h
  · exact ShellSize.ARM64.cmp base s .x8 .x5
  · rfl
  · rfl
  · exact ShellSize.ARM64.cmp base s .x9 .x5
  · rfl
  · exact add base s .x10 .x6 .x9
  · exact add base s .x11 .x3 .x9
  · change s.mem.canRead (s.readReg64 .x10 + 0#64) 1 = true at grant
    rw [BitVec.add_zero] at grant
    change (program base).evalInst (.ldr .W32 .B8 false .x10 (.Offset .x10 0)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, State.writeReg, stepEffect, write,
      BitVec.setWidth_setWidth_of_le, grant]
  · change s.mem.canRead (s.readReg64 .x11 + 24#64) 1 = true at grant
    change (program base).evalInst (.ldr .W32 .B8 false .x11 (.Offset .x11 24)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, State.writeReg, stepEffect, write,
      BitVec.setWidth_setWidth_of_le, grant]
  · exact ShellSize.ARM64.cmp base s .x10 .x11
  · rfl
  · exact ShellSize.ARM64.add_imm base s .x9 .x9 1
  · rfl
  · exact ShellSize.ARM64.add_imm base s .x3 .x3 456
  · exact ShellSize.ARM64.add_imm base s .x7 .x7 1
  · rfl
  · rfl
  · apply ShellSize.ARM64.store base s .x7 .x2 (by decide)
    simpa [instructions, permitted, evalAddrMode] using grant
  · rfl
  · rfl

end Libp2p.TopicFind.ARM64
