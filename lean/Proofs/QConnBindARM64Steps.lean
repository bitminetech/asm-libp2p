import Requirements.QConnBindARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.QConnBind.ARM64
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
def mapOperand (s : State) : Addr := s.readReg64 x4 + (s.readReg64 x2 <<< (2 : Nat))

def effect (i : Fin 19) (s : State) : State :=
  match i.val with
  | 0 => load s x2 (s.readReg64 x1 + 0)
  | 1 => load s x3 (s.readReg64 x1 + 8)
  | 2 => write s x4 (s.readReg64 .x0 + s.readReg64 x3)
  | 3 => store s (s.readReg64 x4 + 1664) (s.readReg64 x2)
  | 4 => write s x2 (lowWord (s.readReg64 x2))
  | 5 => load s x4 (s.readReg64 .x0 + 1304)
  | 6 => (s.setPState (compareFlags (s.readReg64 x2) (s.readReg64 x4))).advancePC
  | 7 => if s.pstate.c then s.setPC (s.pc + 40) else s.advancePC
  | 8 => load s x4 (s.readReg64 .x0 + 1296)
  | 9 => write s x3 (s.readReg64 x3 - s.readReg64 x4)
  | 10 => write s x3 (s.readReg64 x3 >>> (4 : Nat))
  | 11 => write s x4 0x8fd9
  | 12 => write s x4 (lowWord ((lowWord (s.readReg64 x4) &&& 0xffffffff0000ffff#64) ||| 0xd8fd0000#64))
  | 13 => write s x3 (((s.readReg64 x3).setWidth 32 * (s.readReg64 x4).setWidth 32 : BitVec 32).setWidth 64)
  | 14 => load s x4 (s.readReg64 .x0 + 1496)
  | 15 => write s x4 (s.readReg64 .x0 + s.readReg64 x4)
  | 16 => (s.setMem (s.mem.write32 (mapOperand s) ((s.readReg64 x3).setWidth 32))).advancePC
  | 17 => write s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

private theorem add (a b : Addr) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

private theorem sub (a b : Addr) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem fixedLoad (base : Addr) (s : State) (dst : Reg) (offset : Addr)
    (grant : s.mem.canRead (s.readReg64 x1 + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset x1 offset)) s =
      load s dst (s.readReg64 x1 + offset) := by
  simp [program, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, load, write]

private theorem putHandle (base : Addr) (s : State)
    (grant : s.mem.canWrite (s.readReg64 x4 + 1664#64) 8 = true) :
    (program base).evalInst (.str .X64 x2 (.Offset x4 1664)) s =
      store s (s.readReg64 x4 + 1664) (s.readReg64 x2) := by
  simp [program, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.writeSized, store]

private theorem putMap (base : Addr) (s : State)
    (grant : s.mem.canWrite (mapOperand s) 4 = true) :
    (program base).evalInst (.str .W32 x3 (.RegOffset x4 x2 .UXTX 2)) s =
      (s.setMem (s.mem.write32 (mapOperand s) ((s.readReg64 x3).setWidth 32))).advancePC := by
  simp [program, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, show s.mem.canWrite (s.readReg64 x4 + (s.readReg64 x2 <<< (2 : Nat))) 4 = true from grant, Memory.writeSized, mapOperand]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
theorem instruction_effect (base : Addr) (i : Fin 19) (s : State)
    (grant : accessGranted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
      i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedLoad base s x2 0 grant
  · exact fixedLoad base s x3 8 grant
  · change write s x4 (AddWithCarry64 (s.readReg64 .x0) (s.readReg64 x3 <<< (0 : Nat)) false).1 = _
    rw [BitVec.shiftLeft_zero, add]; rfl
  · exact putHandle base s grant
  · change write s x2 (lowWord (lowWord (0#64 |||
        ((((lowWord (s.readReg64 x2)).setWidth 32) <<< (0 : Nat)).setWidth 64)))) = _
    rw [BitVec.shiftLeft_zero, BitVec.zero_or]
    have low (v : Addr) : lowWord (lowWord v) = lowWord v := by
      unfold lowWord
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    simp only [lowWord, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]; rfl
  · exact Libp2p.ShellSize.ARM64.load base s x4 1304 grant
  · change (s.setPState (compareFlags (s.readReg64 x2) (s.readReg64 x4 <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero]; rfl
  · rfl
  · exact Libp2p.ShellSize.ARM64.load base s x4 1296 grant
  · change write s x3 (AddWithCarry64 (s.readReg64 x3) (~~~(s.readReg64 x4 <<< (0 : Nat))) true).1 = _
    rw [BitVec.shiftLeft_zero, sub]; rfl
  · rfl
  · rfl
  · rfl
  · change write s x3 (lowWord ((0#32 + (s.readReg64 x3).setWidth 32 *
        (s.readReg64 x4).setWidth 32).setWidth 64)) = _
    rw [BitVec.zero_add]
    simp only [lowWord, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rfl
  · exact Libp2p.ShellSize.ARM64.load base s x4 1496 grant
  · change write s x4 (AddWithCarry64 (s.readReg64 .x0) (s.readReg64 x4 <<< (0 : Nat)) false).1 = _
    rw [BitVec.shiftLeft_zero, add]; rfl
  · exact putMap base s grant
  · rfl
  · rfl

end Libp2p.QConnBind.ARM64
