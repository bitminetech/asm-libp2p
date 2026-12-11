import Requirements.HandleARM64
import Proofs.HandleReference
import Proofs.ShellSizeARM64Steps

namespace Libp2p.Handle.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry StepsN)

def load (s : State) (reg : Reg) (address : Val) : State :=
  (s.writeReg64 reg (s.mem.read64 address)).advancePC

def store (s : State) (address value : Val) : State :=
  (s.setMem (s.mem.write64 address value)).advancePC

def write (s : State) (reg : Reg) (value : Val) : State :=
  (s.writeReg64 reg value).advancePC

def effect (i : Fin 11) (s : State) : State :=
  match i.val with
  | 0 => load s x3 (s.readReg64 .x1)
  | 1 => load s x4 (s.readReg64 .x1 + 8)
  | 2 => write s x4 (s.readReg64 x3 - s.readReg64 x4)
  | 3 => load s .x1 (s.readReg64 .x1 + 16)
  | 4 => write s x4 (s.readReg64 x4 * s.readReg64 .x1)
  | 5 => write s x4 ((s.readReg64 x4).extractLsb' 5 32 |>.setWidth 64)
  | 6 => load s x3 (s.readReg64 .x0 + s.readReg64 x3)
  | 7 => write s x4 (s.readReg64 x4 ||| (s.readReg64 x3 <<< 32))
  | 8 => store s (s.readReg64 x2) (s.readReg64 x4)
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
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, load]
  | gpr i =>
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, load]

private theorem indexedLoad (base : Val) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0 + s.readReg64 x3) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false x3 (.RegOffset .x0 x3 .UXTX 0)) s =
      load s x3 (s.readReg64 .x0 + s.readReg64 x3) := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, extendVal, grant, State.writeReg, Memory.readSized, load]

private theorem extractValue (s : State) (base : Val) :
    (program base).evalInst (.bitfield .W64 .UBFM x4 x4 5 36) s =
    write s x4 ((s.readReg64 x4).extractLsb' 5 32 |>.setWidth 64) := by
  have bits (input : Val) :
      (input >>> (5 : Nat)) &&& 0xffffffff#64 =
        (input.extractLsb' 5 32).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [show 0xffffffff#64 = (BitVec.allOnes 32).setWidth 64 from rfl]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    by_cases small : i < 32 <;> simp [small]
  unfold Program.evalInst execInstWithSvc execBitfield
  simp [write, State.readReg, State.writeReg]
  rw [show evalBitfield .W64 .UBFM (s.readReg64 x4) (s.readReg64 x4) 5 36 =
    (s.readReg64 x4 >>> 5) &&& 0xffffffff#64 from rfl, bits]

set_option maxRecDepth 4000 in
set_option linter.unusedSimpArgs false in
theorem instruction_effect (base : Val) (i : Fin 11) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := fixedLoad base s x3 .x1 (0#64) (by decide) grant
    rw [BitVec.add_zero] at h
    exact h
  · exact fixedLoad base s x4 .x1 8 (by decide) grant
  · change (s.writeReg64 x4 (AddWithCarry64 (s.readReg64 x3)
      (~~~(s.readReg64 x4 <<< (0 : Nat))) true).1).advancePC =
      (s.writeReg64 x4 (s.readReg64 x3 - s.readReg64 x4)).advancePC
    have sub (a b : Val) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
      change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
      rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
      change 1#64 + (~~~b + a) = _
      rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
        BitVec.add_comm, ← BitVec.sub_eq_add_neg]
    simp only [BitVec.shiftLeft_zero, sub]
  · exact fixedLoad base s .x1 .x1 16 (by decide) grant
  · change (s.writeReg64 x4 (0#64 + s.readReg64 x4 * s.readReg64 .x1)).advancePC =
      (s.writeReg64 x4 (s.readReg64 x4 * s.readReg64 .x1)).advancePC
    rw [BitVec.zero_add]
  · exact extractValue s base
  · apply indexedLoad
    change s.mem.canRead ((evalAddrMode s (.RegOffset .x0 x3 .UXTX 0)).1) 8 = true at grant
    simpa [evalAddrMode, extendVal] using grant
  · rfl
  · apply Libp2p.ShellSize.ARM64.store base s x4 x2 (by decide)
    change s.mem.canWrite (s.readReg64 x2 + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  · rfl
  · rfl

end Libp2p.Handle.ARM64
