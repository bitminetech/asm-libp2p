import Requirements.QConnOfARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.QConnOf.ARM64
set_option linter.unusedSimpArgs false
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
def write (s : State) (r : Reg) (v : Addr) : State :=
  (s.writeReg64 r v).advancePC

def load (s : State) (r : Reg) (address : Addr) : State :=
  write s r (s.mem.read64 address)

def store (s : State) (address value : Addr) : State :=
  (s.setMem (s.mem.write64 address value)).advancePC

def lowWord (x : Addr) : Addr := (x.setWidth 32).setWidth 64

def load32 (s : State) (r : Reg) (address : Addr) : State :=
  write s r ((s.mem.read32 address).setWidth 64)

def mapOperand (s : State) : Addr := s.readReg64 x5 + (s.readReg64 x3 <<< (2 : Nat))

def tstFlags (word : Addr) : PState :=
  let masked := word &&& 1024#64
  ⟨masked.getMsbD 0, masked == 0, false, false⟩

def effect (i : Fin 26) (s : State) : State :=
  match i.val with
  | 0 => load s x1 (s.readReg64 x1 + 0)
  | 1 => write s x3 (lowWord (s.readReg64 x1))
  | 2 => load s x4 (s.readReg64 .x0 + 1304)
  | 3 => (s.setPState (compareFlags (s.readReg64 x3) (s.readReg64 x4))).advancePC
  | 4 => if s.pstate.c then s.setPC (s.pc + 72) else s.advancePC
  | 5 => load s x5 (s.readReg64 .x0 + 1496)
  | 6 => write s x5 (s.readReg64 .x0 + s.readReg64 x5)
  | 7 => load32 s x6 (mapOperand s)
  | 8 => (s.setPState (compareFlags (s.readReg64 x6) (s.readReg64 x4))).advancePC
  | 9 => if s.pstate.c then s.setPC (s.pc + 52) else s.advancePC
  | 10 => load s x7 (s.readReg64 .x0 + 1296)
  | 11 => write s x8 1680
  | 12 => write s x7 (s.readReg64 x7 + s.readReg64 x6 * s.readReg64 x8)
  | 13 => write s x8 (s.readReg64 .x0 + s.readReg64 x7)
  | 14 => load32 s x9 (s.readReg64 x8 + 4)
  | 15 => if lowWord (s.readReg64 x9) == 0 then s.setPC (s.pc + 28) else s.advancePC
  | 16 => load s x9 (s.readReg64 x8 + 8)
  | 17 => (s.setPState (tstFlags (s.readReg64 x9))).advancePC
  | 18 => if s.pstate.z then s.setPC (s.pc + 16) else s.advancePC
  | 19 => load s x9 (s.readReg64 x8 + 1664)
  | 20 => (s.setPState (compareFlags (s.readReg64 x9) (s.readReg64 x1))).advancePC
  | 21 => if s.pstate.z then s.setPC (s.pc + 8) else s.advancePC
  | 22 => write s x7 0
  | 23 => store s (s.readReg64 x2) (s.readReg64 x7)
  | 24 => write s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

private theorem add (a b : Addr) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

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


private theorem fixedLoad32 (base : Addr) (s : State)
    (grant : s.mem.canRead (s.readReg64 x8 + 4) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false x9 (.Offset x8 4)) s =
      load32 s x9 (s.readReg64 x8 + 4) := by
  change s.mem.canRead (s.readReg64 x8 + 4#64) 4 = true at grant
  simp [program, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized,
    State.writeReg, load32, write, BitVec.setWidth_setWidth_of_le]

private theorem indexedLoad32 (base : Addr) (s : State)
    (grant : s.mem.canRead (mapOperand s) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false x6 (.RegOffset x5 x3 .UXTX 2)) s =
      load32 s x6 (mapOperand s) := by
  change s.mem.canRead (s.readReg64 x5 + s.readReg64 x3 <<< 2) 4 = true at grant
  simp [program, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, mapOperand, grant,
    Memory.readSized, State.writeReg, load32, write, BitVec.setWidth_setWidth_of_le]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 7000000 in
theorem instruction_effect (base : Addr) (i : Fin 26) (s : State)
    (grant : accessGranted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s x1 x1 0 (by decide) grant
  · change write s x3 (lowWord (lowWord (0#64 |||
      ((((lowWord (s.readReg64 x1)).setWidth 32) <<< (0 : Nat)).setWidth 64)))) = _
    rw [BitVec.shiftLeft_zero, BitVec.zero_or]
    simp only [lowWord, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]; rfl
  · exact Libp2p.ShellSize.ARM64.load base s x4 1304 grant
  · change (s.setPState (compareFlags (s.readReg64 x3) (s.readReg64 x4 <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero]; rfl
  · rfl
  · exact Libp2p.ShellSize.ARM64.load base s x5 1496 grant
  · change write s x5 (AddWithCarry64 (s.readReg64 .x0) (s.readReg64 x5 <<< (0 : Nat)) false).1 = _
    rw [BitVec.shiftLeft_zero, add]; rfl
  · exact indexedLoad32 base s grant
  · change (s.setPState (compareFlags (s.readReg64 x6) (s.readReg64 x4 <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero]; rfl
  · rfl
  · exact Libp2p.ShellSize.ARM64.load base s x7 1296 grant
  · rfl
  · rfl
  · change write s x8 (AddWithCarry64 (s.readReg64 .x0) (s.readReg64 x7 <<< (0 : Nat)) false).1 = _
    rw [BitVec.shiftLeft_zero, add]; rfl
  · exact fixedLoad32 base s grant
  · rfl
  · exact fixedLoad base s x9 x8 8 (by decide) grant
  · rfl
  · rfl
  · exact fixedLoad base s x9 x8 1664 (by decide) grant
  · change (s.setPState (compareFlags (s.readReg64 x9) (s.readReg64 x1 <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero]; rfl
  · rfl
  · rfl
  · apply ShellSize.ARM64.store base s x7 x2 (by decide)
    change s.mem.canWrite (s.readReg64 x2 + 0#64) 8 = true at grant
    simpa using grant
  · rfl
  · rfl

end Libp2p.QConnOf.ARM64
