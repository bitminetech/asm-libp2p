import Models.PeerReleaseARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellLayoutARM64Steps

namespace Libp2p.PeerRelease.ARM64

open Arm64

private abbrev Val := BitVec 64
open Libp2p.VarintLength.ARM64 (compareFlags)

def write (s : State) (r : Reg) (value : Val) : State := (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def stepEffect (s : State) (i : Nat) : State :=
  match i with
  | 0 => load s .x3 (s.readReg64 .x0)
  | 1 => (s.setMem (s.mem.write32 (s.readReg64 .x2 + 4) 0)).advancePC
  | 2 => write s .x2 0
  | 3 => (s.setPState (compareFlags (s.readReg64 .x2) (s.readReg64 .x3))).advancePC
  | 4 => if s.pstate.z then s.setPC (s.pc + 20) else s.advancePC
  | 5 => (s.setMem (s.mem.write64 (s.readReg64 .x1) 0)).advancePC
  | 6 => write s .x1 (s.readReg64 .x1 + 8)
  | 7 => write s .x2 (s.readReg64 .x2 + 1)
  | 8 => s.setPC (s.pc + (-20))
  | 9 => write s .x0 0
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
theorem instruction_effect (base : Val) (i : Fin 11) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change s.mem.canRead (s.readReg64 .x0 + 0#64) 8 = true at grant
    simpa using fixedLoad base s .x3 .x0 0 (by decide) grant
  · change s.mem.canWrite (s.readReg64 .x2 + 4#64) 4 = true at grant
    simp [instructions, program, Program.evalInst, execInstWithSvc, execStr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.writeSized, stepEffect, MemWidth.bytes, grant, show s.readReg64 .xzr = 0#64 from rfl]
  · rfl
  · exact ShellSize.ARM64.cmp base s .x2 .x3
  · rfl
  · apply ShellSize.ARM64.store base s .xzr .x1 (by decide)
    simpa [instructions, permitted, evalAddrMode] using grant
  · exact ShellSize.ARM64.add_imm base s .x1 .x1 8
  · exact ShellSize.ARM64.add_imm base s .x2 .x2 1
  · rfl
  · rfl
  · rfl

end Libp2p.PeerRelease.ARM64
