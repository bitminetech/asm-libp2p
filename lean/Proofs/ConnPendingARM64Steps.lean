import Models.ConnPendingARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellLayoutARM64Steps

namespace Libp2p.ConnPending.ARM64

open Arm64

private abbrev Val := BitVec 64
open Libp2p.VarintLength.ARM64 (compareFlags)

def write (s : State) (r : Reg) (value : Val) : State := (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def stepEffect (s : State) (i : Nat) : State :=
  match i with
  | 0 => load s .x3 (s.readReg64 .x0 + 1312)
  | 1 => load s .x4 (s.readReg64 .x1 + 1520)
  | 2 => write s .x7 1
  | 3 => load s .x10 (s.readReg64 .x1 + 1496)
  | 4 => if (s.readReg64 .x10 == 0#64) != true then s.setPC (s.pc + 124) else s.advancePC
  | 5 => load s .x10 (s.readReg64 .x1 + 1632)
  | 6 => if (s.readReg64 .x10 == 0#64) != true then s.setPC (s.pc + 116) else s.advancePC
  | 7 => write s .x5 368
  | 8 => write s .x6 sentinel
  | 9 => write s .x12 294
  | 10 => write s .x13 8
  | 11 => (s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 .x6))).advancePC
  | 12 => if s.pstate.z then s.setPC (s.pc + 88) else s.advancePC
  | 13 => write s .x8 (s.readReg64 .x3 + s.readReg64 .x4 * s.readReg64 .x5)
  | 14 => write s .x9 (s.readReg64 .x0 + s.readReg64 .x8)
  | 15 => load s .x10 (s.readReg64 .x9 + 24)
  | 16 => write s .x11 (s.readReg64 .x10 &&& s.readReg64 .x12)
  | 17 => if (s.readReg64 .x11 == 0#64) != true then s.setPC (s.pc + 72) else s.advancePC
  | 18 => write s .x11 (s.readReg64 .x10 &&& 24#64)
  | 19 => (s.setPState (compareFlags (s.readReg64 .x11) (s.readReg64 .x13))).advancePC
  | 20 => if s.pstate.z then s.setPC (s.pc + 60) else s.advancePC
  | 21 => load s .x10 (s.readReg64 .x9 + 80)
  | 22 => write s .x11 (s.readReg64 .x10 &&& 0xffffffffffff0000#64)
  | 23 => if (s.readReg64 .x11 == 0#64) != true then s.setPC (s.pc + 48) else s.advancePC
  | 24 => load s .x10 (s.readReg64 .x9 + 88)
  | 25 => (s.setPState (compareFlags (s.readReg64 .x10) (s.readReg64 .x6))).advancePC
  | 26 => if s.pstate.z then s.setPC (s.pc + 24) else s.advancePC
  | 27 => load s .x10 (s.readReg64 .x1 + 8)
  | 28 => write s .x11 (s.readReg64 .x10 &&& 2#64)
  | 29 => if (s.readReg64 .x11 == 0#64) then s.setPC (s.pc + 24) else s.advancePC
  | 30 => load s .x10 (s.readReg64 .x9 + 64)
  | 31 => if (s.readReg64 .x10 == 0#64) != true then s.setPC (s.pc + 16) else s.advancePC
  | 32 => load s .x4 (s.readReg64 .x9 + 112)
  | 33 => s.setPC (s.pc + (-88))
  | 34 => write s .x7 0
  | 35 => (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x7))).advancePC
  | 36 => write s .x0 0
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
theorem instruction_effect (base : Val) (i : Fin 38) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s .x3 .x0 1312 (by decide) grant
  · exact fixedLoad base s .x4 .x1 1520 (by decide) grant
  · rfl
  · exact fixedLoad base s .x10 .x1 1496 (by decide) grant
  · rfl
  · exact fixedLoad base s .x10 .x1 1632 (by decide) grant
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ShellSize.ARM64.cmp base s .x4 .x6
  · rfl
  · rfl
  · exact add base s .x9 .x0 .x8
  · exact fixedLoad base s .x10 .x9 24 (by decide) grant
  · change write s .x11 (s.readReg64 .x10 &&& (s.readReg64 .x12 <<< (0 : Nat))) =
      write s .x11 (s.readReg64 .x10 &&& s.readReg64 .x12)
    rw [BitVec.shiftLeft_zero]
  · rfl
  · rfl
  · exact ShellSize.ARM64.cmp base s .x11 .x13
  · rfl
  · exact fixedLoad base s .x10 .x9 80 (by decide) grant
  · rfl
  · rfl
  · exact fixedLoad base s .x10 .x9 88 (by decide) grant
  · exact ShellSize.ARM64.cmp base s .x10 .x6
  · rfl
  · exact fixedLoad base s .x10 .x1 8 (by decide) grant
  · rfl
  · rfl
  · exact fixedLoad base s .x10 .x9 64 (by decide) grant
  · rfl
  · exact fixedLoad base s .x4 .x9 112 (by decide) grant
  · rfl
  · rfl
  · apply ShellSize.ARM64.store base s .x7 .x2 (by decide)
    simpa [instructions, permitted, evalAddrMode] using grant
  · rfl
  · rfl

end Libp2p.ConnPending.ARM64
