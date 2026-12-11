import Requirements.SlotARM64
import Proofs.SlotReference
import Proofs.ShellSizeARM64Steps

namespace Libp2p.Slot.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry StepsN)

def load (s : State) (reg : Reg) (address : Val) : State :=
  (s.writeReg64 reg (s.mem.read64 address)).advancePC

def store (s : State) (address value : Val) : State :=
  (s.setMem (s.mem.write64 address value)).advancePC

def write (s : State) (reg : Reg) (value : Val) : State :=
  (s.writeReg64 reg value).advancePC

def compare32 (left right : Val) : PState :=
  (evalAddSub .W32 .SUBS left right none).2.getD PState.zero

def effect (i : Fin 19) (s : State) : State :=
  match i.val with
  | 0 => load s x4 (s.readReg64 x2)
  | 1 => write s x5 (low32 (s.readReg64 x4))
  | 2 => load s x6 (s.readReg64 .x1 + 8)
  | 3 => write s x7 0
  | 4 => (s.setPState (compareFlags (s.readReg64 x5) (s.readReg64 x6))).advancePC
  | 5 => if s.pstate.c then s.setPC (s.pc + 44) else s.advancePC
  | 6 => load s x6 (s.readReg64 .x1 + 16)
  | 7 => load s x8 (s.readReg64 .x1)
  | 8 => write s x5 (s.readReg64 x8 + s.readReg64 x5 * s.readReg64 x6)
  | 9 => load s x6 (s.readReg64 .x0 + s.readReg64 x5)
  | 10 => write s x4 (high32 (s.readReg64 x4))
  | 11 => (s.setPState (compare32 (s.readReg64 x6) (s.readReg64 x4))).advancePC
  | 12 => if !s.pstate.z then s.setPC (s.pc + 16) else s.advancePC
  | 13 => write s x6 (high32 (s.readReg64 x6))
  | 14 => if s.readReg64 x6 = 0 then s.setPC (s.pc + 8) else s.advancePC
  | 15 => write s x7 (s.readReg64 x5)
  | 16 => store s (s.readReg64 x3) (s.readReg64 x7)
  | 17 => write s .x0 0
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
    (grant : s.mem.canRead (s.readReg64 .x0 + s.readReg64 x5) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false x6 (.RegOffset .x0 x5 .UXTX 0)) s =
      load s x6 (s.readReg64 .x0 + s.readReg64 x5) := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, extendVal, grant, State.writeReg, Memory.readSized, load]

set_option maxRecDepth 4000 in
set_option linter.unusedSimpArgs false in
theorem instruction_effect (base : Val) (i : Fin 19) (s : State)
    (grant : permitted s instructions[i.val]) :
    (program base).evalInst instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change _ = load s x4 (s.readReg64 x2)
    have h := fixedLoad base s x4 x2 (0#64) (by decide) grant
    rw [BitVec.add_zero] at h
    exact h
  · change (program base).evalInst (.logicalShift .W32 .ORR x5 .xzr x4 .LSL 0) s = _
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal,
      State.readReg, State.readReg64, State.readReg32, State.writeReg, shift32, low32, write, effect]
  · exact fixedLoad base s x6 .x1 8 (by decide) grant
  · rfl
  · exact Libp2p.ShellSize.ARM64.cmp base s x5 x6
  · rfl
  · exact fixedLoad base s x6 .x1 16 (by decide) grant
  · change _ = load s x8 (s.readReg64 .x1)
    have h := fixedLoad base s x8 .x1 (0#64) (by decide) grant
    rw [BitVec.add_zero] at h
    exact h
  · rfl
  · apply indexedLoad
    change s.mem.canRead ((evalAddrMode s (.RegOffset .x0 x5 .UXTX 0)).1) 8 = true at grant
    simpa [evalAddrMode, extendVal] using grant
  · rfl
  · change (program base).evalInst (.addSubShift .W32 .SUBS .xzr x6 x4 .LSL 0) s = _
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal,
      compare32, evalAddSub, State.readReg, State.readReg32, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, shift32, effect]
  · rfl
  · rfl
  · exact Libp2p.ShellSize.ARM64.branch_zero base s x6 8
  · change (program base).evalInst (.logicalShift .W64 .ORR x7 .xzr x5 .LSL 0) s = _
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal,
      State.readReg, State.readReg64, State.writeReg, shift64, write, effect]
  · apply Libp2p.ShellSize.ARM64.store base s x7 x3 (by decide)
    change s.mem.canWrite (s.readReg64 x3 + 0#64) 8 = true at grant
    rw [BitVec.add_zero] at grant
    exact grant
  · rfl
  · rfl

theorem compare32_zero (x y : Val) : (compare32 x y).z = (low32 x == low32 y) := by
  change (((1#33 + ((~~~(y.setWidth 32)).setWidth 33 + (x.setWidth 32).setWidth 33)).setWidth 32 :
    BitVec 32) == 0) = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 33)]
  rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq]
  unfold low32
  generalize x.setWidth 32 = a
  generalize y.setWidth 32 = b
  have difference : 1#32 + (~~~b + a) = a - b := calc
    _ = a + (~~~b + 1#32) := by ac_rfl
    _ = a - b := by rw [← BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]
  change (1#32 + (~~~b + a) == 0) = _
  rw [difference]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add]
  change a = (0#32) + b ↔ _
  rw [BitVec.zero_add]
  change a = b ↔ a.setWidth 64 = b.setWidth 64
  constructor
  · exact congrArg _
  · intro same
    have truncated := congrArg (BitVec.setWidth 32) same
    simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] using truncated

end Libp2p.Slot.ARM64
