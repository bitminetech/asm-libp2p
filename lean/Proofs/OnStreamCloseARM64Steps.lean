import Models.OnStreamCloseARM64Contract
import Proofs.ShellSizeARM64Steps
import Proofs.ShellLayoutARM64Steps

namespace Libp2p.OnStreamClose.ARM64

open Arm64
open Libp2p.Slot (low32 high32)

private abbrev Val := BitVec 64
open Libp2p.VarintLength.ARM64 (compareFlags)

def write (s : State) (r : Reg) (value : Val) : State := (s.writeReg64 r value).advancePC

def load (s : State) (r : Reg) (address : Val) : State :=
  write s r (s.mem.read64 address)

def compare32 (left right : Val) : PState :=
  (evalAddSub .W32 .SUBS left right none).2.getD PState.zero

def stepEffect (s : State) (i : Nat) : State :=
  match i with
  | 0 => load s .x4 (s.readReg64 .x1 + 16)
  | 1 => write s .x5 (low32 (s.readReg64 .x4))
  | 2 => load s .x6 (s.readReg64 .x0 + 1320)
  | 3 => (s.setPState (compareFlags (s.readReg64 .x5) (s.readReg64 .x6))).advancePC
  | 4 => if s.pstate.c then s.setPC (s.pc + 72) else s.advancePC
  | 5 => write s .x6 368
  | 6 => load s .x8 (s.readReg64 .x0 + 1312)
  | 7 => write s .x5 (s.readReg64 .x8 + s.readReg64 .x5 * s.readReg64 .x6)
  | 8 => write s .x3 (s.readReg64 .x0 + s.readReg64 .x5)
  | 9 => load s .x6 (s.readReg64 .x3)
  | 10 => write s .x4 (high32 (s.readReg64 .x4))
  | 11 => (s.setPState (compare32 (s.readReg64 .x6) (s.readReg64 .x4))).advancePC
  | 12 => if !s.pstate.z then s.setPC (s.pc + 40) else s.advancePC
  | 13 => write s .x6 (high32 (s.readReg64 .x6))
  | 14 => if s.readReg64 .x6 = 0 then s.setPC (s.pc + 32) else s.advancePC
  | 15 => load s .x7 (s.readReg64 .x3 + 32)
  | 16 => (s.setPState (compareFlags (s.readReg64 .x7) 3#64)).advancePC
  | 17 => if !s.pstate.z then s.setPC (s.pc + 20) else s.advancePC
  | 18 => load s .x7 (s.readReg64 .x3 + 24)
  | 19 => if (s.readReg64 .x7).getLsbD 7 then s.advancePC else s.setPC (s.pc + 12)
  | 20 => write s .x7 (s.readReg64 .x7 ||| 8#64)
  | 21 => (s.setMem (s.mem.write64 (s.readReg64 .x3 + 24) (s.readReg64 .x7))).advancePC
  | 22 => write s .x0 0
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
theorem instruction_effect (base : Val) (i : Fin 24) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s .x4 .x1 16 (by decide) grant
  · change (program base).evalInst (.logicalShift .W32 .ORR .x5 .xzr .x4 .LSL 0) s = _
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal,
      State.readReg, State.readReg64, State.readReg32, State.writeReg, shift32, low32, write, stepEffect]
  · exact fixedLoad base s .x6 .x0 1320 (by decide) grant
  · exact ShellSize.ARM64.cmp base s .x5 .x6
  · rfl
  · rfl
  · exact fixedLoad base s .x8 .x0 1312 (by decide) grant
  · rfl
  · exact add base s .x3 .x0 .x5
  · have h := fixedLoad base s .x6 .x3 0#64 (by decide) grant
    rw [BitVec.add_zero] at h
    exact h
  · rfl
  · change (program base).evalInst (.addSubShift .W32 .SUBS .xzr .x6 .x4 .LSL 0) s = _
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal,
      compare32, evalAddSub, State.readReg, State.readReg32, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, shift32, stepEffect]
  · rfl
  · rfl
  · simp [stepEffect,program,Program.evalInst,execInstWithSvc,instructions,State.readReg]
  · exact fixedLoad base s .x7 .x3 32 (by decide) grant
  · rfl
  · rfl
  · exact fixedLoad base s .x7 .x3 24 (by decide) grant
  · change (program base).evalInst (.tbz .W32 false .x7 7 12) s = _
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.readReg32,stepEffect]
    split <;> simp_all
  · rfl
  · change s.mem.canWrite (s.readReg64 .x3 + 24#64) 8 = true at grant
    change (program base).evalInst (.str .X64 .x7 (.Offset .x3 24)) s = _
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.writeSized, grant, stepEffect]
  · rfl
  · rfl

end Libp2p.OnStreamClose.ARM64
