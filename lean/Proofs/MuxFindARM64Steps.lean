import Models.MuxFindARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellLayoutARM64Steps

namespace Libp2p.MuxFind.ARM64

open Arm64

private abbrev Val := BitVec 64
open Libp2p.VarintLength.ARM64 (compareFlags)

def write (s : State) (r : Reg) (value : Val) : State := (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def stepEffect (s : State) (i : Nat) : State :=
  match i with
  | 0 => load s .x3 (s.readReg64 .x0 + 1312)
  | 1 => load s .x4 (s.readReg64 .x1)
  | 2 => load s .x5 (s.readReg64 .x1 + 8)
  | 3 => load s .x6 (s.readReg64 .x1 + 16)
  | 4 => write s .x7 368
  | 5 => write s .x11 sentinel
  | 6 => (s.setPState (compareFlags (s.readReg64 .x4) (s.readReg64 .x11))).advancePC
  | 7 => if s.pstate.z then s.setPC (s.pc + 48) else s.advancePC
  | 8 => write s .x8 (s.readReg64 .x3 + s.readReg64 .x4 * s.readReg64 .x7)
  | 9 => write s .x9 (s.readReg64 .x0 + s.readReg64 .x8)
  | 10 => load s .x10 (s.readReg64 .x9 + 16)
  | 11 => (s.setPState (compareFlags (s.readReg64 .x10) (s.readReg64 .x5))).advancePC
  | 12 => if !s.pstate.z then s.setPC (s.pc + 20) else s.advancePC
  | 13 => load s .x10 (s.readReg64 .x9 + 24)
  | 14 => write s .x10 (s.readReg64 .x10 &&& 1#64)
  | 15 => (s.setPState (compareFlags (s.readReg64 .x10) (s.readReg64 .x6))).advancePC
  | 16 => if s.pstate.z then s.setPC (s.pc + 16) else s.advancePC
  | 17 => load s .x4 (s.readReg64 .x9 + 112)
  | 18 => s.setPC (s.pc + (-48))
  | 19 => write s .x8 0
  | 20 => (s.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x8))).advancePC
  | 21 => write s .x0 0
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
theorem instruction_effect (base : Val) (i : Fin 23) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s .x3 .x0 1312 (by decide) grant
  · change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true at grant
    simpa using fixedLoad base s .x4 .x1 0 (by decide) grant
  · exact fixedLoad base s .x5 .x1 8 (by decide) grant
  · exact fixedLoad base s .x6 .x1 16 (by decide) grant
  · rfl
  · rfl
  · exact ShellSize.ARM64.cmp base s .x4 .x11
  · rfl
  · rfl
  · exact add base s .x9 .x0 .x8
  · exact fixedLoad base s .x10 .x9 16 (by decide) grant
  · exact ShellSize.ARM64.cmp base s .x10 .x5
  · rfl
  · exact fixedLoad base s .x10 .x9 24 (by decide) grant
  · rfl
  · exact ShellSize.ARM64.cmp base s .x10 .x6
  · rfl
  · exact fixedLoad base s .x4 .x9 112 (by decide) grant
  · rfl
  · rfl
  · apply ShellSize.ARM64.store base s .x8 .x2 (by decide)
    simpa [instructions, permitted, evalAddrMode] using grant
  · rfl
  · rfl

end Libp2p.MuxFind.ARM64
