import Requirements.IdLessARM64
import Proofs.ShellSizeARM64Steps
import Proofs.CopyARM64Steps

namespace Libp2p.IdLess.ARM64
set_option linter.unusedSimpArgs false
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
def write (s : State) (r : Reg) (v : Addr) : State :=
  (s.writeReg64 r v).advancePC

def load (s : State) (r : Reg) (address : Addr) : State :=
  write s r (s.mem.read64 address)

def store (s : State) (address value : Addr) : State :=
  (s.setMem (s.mem.write64 address value)).advancePC

def cmp32 (a b : Addr) : PState :=
  (AddWithCarry32 (a.setWidth 32) (~~~(b.setWidth 32)) true).2

def loadByte (s : State) (dst src : Reg) : State :=
  write (s.writeReg64 src (s.readReg64 src + 1)) dst
    ((s.mem.read8 (s.readReg64 src)).setWidth 64)

def effect (i : Fin 21) (s : State) : State :=
  match i.val with
  | 0 => load s x1 (s.readReg64 x1 + 0)
  | 1 => load s x3 (s.readReg64 x3 + 0)
  | 2 => write s x7 (s.readReg64 x4)
  | 3 | 13 => (s.setPState (compareFlags (s.readReg64 x1) (s.readReg64 x3))).advancePC
  | 4 => write s x4 (if !s.pstate.c then s.readReg64 x1 else s.readReg64 x3)
  | 5 => if s.readReg64 x4 == 0 then s.setPC (s.pc + 32) else s.advancePC
  | 6 => loadByte s x5 .x0
  | 7 => loadByte s x6 x2
  | 8 => (s.setPState (cmp32 (s.readReg64 x5) (s.readReg64 x6))).advancePC
  | 9 => if !s.pstate.c then s.setPC (s.pc + 32) else s.advancePC
  | 10 => if s.pstate.c && !s.pstate.z then s.setPC (s.pc + 20) else s.advancePC
  | 11 => write s x4 (s.readReg64 x4 - 1)
  | 12 => s.setPC (s.pc - 28)
  | 14 => if !s.pstate.c then s.setPC (s.pc + 12) else s.advancePC
  | 15 => write s x5 0
  | 16 => s.setPC (s.pc + 8)
  | 17 => write s x5 1
  | 18 => store s (s.readReg64 x7) (s.readReg64 x5)
  | 19 => write s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

private theorem fixedLoad (base : Addr) (s : State) (dst src : Reg) (displacement : Addr)
    (noSP : src ≠ .sp) (grant : s.mem.canRead (s.readReg64 src + displacement) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset src displacement)) s =
      load s dst (s.readReg64 src + displacement) := by
  cases src with
  | sp => exact False.elim (noSP rfl)
  | xzr =>
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, load, write]
  | gpr i =>
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, load, write]

private theorem byteLoad (base : Addr) (s : State) (dst src : Reg)
    (regs : (dst = x5 ∧ src = .x0) ∨ (dst = x6 ∧ src = x2))
    (grant : s.mem.canRead (s.readReg64 src) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false dst (.PostIndex src 1)) s = loadByte s dst src := by
  rcases regs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized,
      State.writeReg, loadByte, write, BitVec.setWidth_setWidth_of_le] <;> rfl

set_option maxRecDepth 4500 in
set_option maxHeartbeats 7000000 in
theorem instruction_effect (base : Addr) (i : Fin 21) (s : State)
    (grant : accessGranted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have site : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s x1 x1 0 (by decide) grant
  · exact fixedLoad base s x3 x3 0 (by decide) grant
  · change write s x7 (0#64 ||| (s.readReg64 x4 <<< (0 : Nat))) = _
    simp only [BitVec.shiftLeft_zero, BitVec.zero_or]; rfl
  · change (s.setPState (compareFlags (s.readReg64 x1) (s.readReg64 x3 <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero]; rfl
  · rfl
  · rfl
  · exact byteLoad base s x5 .x0 (Or.inl ⟨rfl, rfl⟩) grant
  · exact byteLoad base s x6 x2 (Or.inr ⟨rfl, rfl⟩) grant
  · change (program base).evalInst (.addSubShift .W32 .SUBS .xzr x5 x6 .LSL 0) s =
      (s.setPState (cmp32 (s.readReg64 x5) (s.readReg64 x6))).advancePC
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift32, evalAddSub,
      State.readReg, State.writeReg, cmp32, BitVec.setWidth_setWidth_of_le] <;> rfl
  · rfl
  · rfl
  · change write s x4 (AddWithCarry64 (s.readReg64 x4) (~~~(1#64)) true).1 = _
    rw [Libp2p.Copy.ARM64.subtract]; rfl
  · change s.setPC (s.pc + (-28#64)) = s.setPC (s.pc - 28#64)
    rw [BitVec.sub_eq_add_neg]
  · change (s.setPState (compareFlags (s.readReg64 x1) (s.readReg64 x3 <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · apply ShellSize.ARM64.store base s x5 x7 (by decide)
    change s.mem.canWrite (s.readReg64 x7 + 0#64) 8 = true at grant
    simpa using grant
  · rfl
  · rfl

end Libp2p.IdLess.ARM64
