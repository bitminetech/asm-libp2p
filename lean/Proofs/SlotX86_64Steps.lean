import Models.SlotX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.Slot.X86_64
open X86
open Libp2p.ShellSize.X86_64 (trunc_quad multiplied imul_low mov_load mov_store mov_reg
  return_step zero_reg32 conditional_branch checked_branch)

def advanced (s : Cpu) (width : Nat) : Cpu := s.setRip (s.rip + BitVec.ofNat 64 width)

def compare (s : Cpu) (sz : Size) (left right : Val) (width : Nat) : Cpu :=
  advanced (s.setFlags (Flags.sub sz left right s.flags)) width

def branch (s : Cpu) (cond : Cc) (width : Nat) (displacement : Val) : Cpu :=
  if cond.eval s.flags then s.setRip (s.rip + BitVec.ofNat 64 width + displacement)
  else advanced s width

def cleared (s : Cpu) : Cpu :=
  advanced ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0) 2

def shiftRight32 (s : Cpu) (r : GPR) : Cpu :=
  let a := s.regs.get r
  let z := high32 a
  let (cf, s₁) := s.undefBit
  let (of, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  advanced ((s₃.setFlags (Flags.shiftFlags .shr .q a z 32 cf of af s.flags)).setReg .q r z) 4

def effect (i : Fin 17) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => advanced (s.setReg .q .r8 (s.mem.readSize .q s.regs.rdx)) 3
  | 1 => advanced (s.setReg .d .r9 (Value.trunc .d s.regs.r8)) 3
  | 2 => cleared s
  | 3 => compare s .q s.regs.r9 (s.mem.readSize .q (s.regs.rsi + 8)) 4
  | 4 => branch s .ae 2 30
  | 5 => multiplied s .r9 s.regs.r9 (s.mem.readSize .q (s.regs.rsi + 16)) 5
  | 6 =>
    let right := s.mem.readSize .q s.regs.rsi
    advanced ((s.setFlags (Flags.add .q s.regs.r9 right s.flags)).setReg .q .r9 (s.regs.r9 + right)) 3
  | 7 => advanced (s.setReg .q .r10 (s.mem.readSize .q (s.regs.rdi + s.regs.r9))) 4
  | 8 => shiftRight32 s .r8
  | 9 => compare s .d (Value.trunc .d s.regs.r10) (Value.trunc .d s.regs.r8) 3
  | 10 => branch s .ne 2 9
  | 11 => shiftRight32 s .r10
  | 12 => branch s .e 2 3
  | 13 => advanced (s.setReg .q .rax s.regs.r9) 3
  | 14 => advanced { s with mem := s.mem.writeSize .q s.regs.rcx s.regs.rax } 3
  | 15 => cleared s
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem shift_step (s : Cpu) (r : GPR) (running : s.ms = none) :
    step ⟨.shift .shr .q (.reg r) (.imm8 32), 4⟩ s = shiftRight32 s r := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Flags.shiftCount, shiftRight32, high32, advanced]

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 17) (s : Cpu) (running : s.ms = none)
    (target : i.val ∈ [4, 10, 12] → canonical (s.rip + BitVec.ofNat 64 2 +
      (if i.val = 4 then 30 else if i.val = 10 then 9 else 3)) = true)
    (returning : i.val = 16 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := mov_load s .r8 .rdx 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · change step ⟨.mov .d (.reg .r9) (.reg .r8), 3⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, effect, advanced]
  · exact zero_reg32 s .rax 2 running
  · change step ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, effect, compare, advanced]
  · change step ⟨.jcc .ae 30, 2⟩ s = branch s .ae 2 30
    rw [conditional_branch _ _ _ _ running]
    unfold branch
    have ok : canonical (s.rip + 2#64 + 30#64) = true := target (show 4 ∈ [4, 10, 12] by decide)
    split
    · exact checked_branch s _ ok
    · rfl
  · change step ⟨.imulr .q .r9 (.mem {base := some .rsi, disp := 16}) none, 5⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, imul_low, multiplied, effect]
  · change step ⟨.bin .add .q (.reg .r9) (.mem {base := some .rsi}), 3⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Flags.addResult, effect, advanced]
  · change step ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, index := some .r9}), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Scale.toVal, effect, advanced]
  · exact shift_step s .r8 running
  · change step ⟨.bin .cmp .d (.reg .r10) (.reg .r8), 3⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Regs.get, effect, compare, advanced]
  · change step ⟨.jcc .ne 9, 2⟩ s = branch s .ne 2 9
    rw [conditional_branch _ _ _ _ running]
    unfold branch
    have ok : canonical (s.rip + 2#64 + 9#64) = true := target (show 10 ∈ [4, 10, 12] by decide)
    split
    · exact checked_branch s _ ok
    · rfl
  · exact shift_step s .r10 running
  · change step ⟨.jcc .e 3, 2⟩ s = branch s .e 2 3
    rw [conditional_branch _ _ _ _ running]
    unfold branch
    have ok : canonical (s.rip + 2#64 + 3#64) = true := target (show 12 ∈ [4, 10, 12] by decide)
    split
    · exact checked_branch s _ ok
    · rfl
  · exact mov_reg s .rax .r9 3 running
  · have h := mov_store s .rax .rcx 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

theorem trunc_double (v : Val) : Value.trunc .d v = low32 v := by
  apply BitVec.eq_of_getElem_eq
  intro i inside
  have mask : (Size.d.mask).getLsbD i = decide (i < 32) := by
    have each (n : Fin 64) : (Size.d.mask).getLsbD n.val = decide (n.val < 32) := by
      decide +revert +kernel
    exact each ⟨i, inside⟩
  simp only [Value.trunc, low32, BitVec.getElem_and, BitVec.getElem_setWidth]
  rw [← BitVec.getLsbD_eq_getElem (x := Size.d.mask), mask]
  by_cases lo : i < 32
  · simp [lo, BitVec.getLsbD_eq_getElem, inside]
  · simp [lo]

theorem writtenDouble (s : Cpu) (dst : GPR) (v : Val) :
    (s.setReg .d dst v).regs.get dst = low32 v := by
  simp [Cpu.setReg, Regs.get_set_same, Value.writeView, trunc_double]

theorem compare_aboveEq (s : Cpu) (x y : Val) (w : Nat) :
    Cc.eval .ae (compare s .q x y w).flags = !decide (x < y) := by
  simpa only [BitVec.lt_def] using congrArg Bool.not
    (Libp2p.ShellSize.X86_64.condition_below s.flags x y)

theorem compare_ne (s : Cpu) (x y : Val) (w : Nat) :
    Cc.eval .ne (compare s .d x y w).flags = !(low32 x == low32 y) := by
  change (!Value.isZero .d (Flags.subResult .d x y)) = _
  unfold Value.isZero Flags.subResult
  rw [trunc_double]
  simp only [trunc_double]
  congr 1
  change (low32 (low32 (x - y)) == 0#64) = _
  unfold low32
  rw [BitVec.setWidth_setWidth_of_le ((x - y).setWidth 32) (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  change (((x - y).setWidth 32).setWidth 64 == 0#64) = _
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide : 32 ≤ 64),
    BitVec.setWidth_neg_of_le (by decide : 32 ≤ 64), ← BitVec.sub_eq_add_neg]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro zero
    have small := congrArg (BitVec.setWidth 32) zero
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] at small
    have diff : x.setWidth 32 - y.setWidth 32 = 0#32 := small
    rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add] at diff
    exact congrArg _ diff
  · intro eq
    have truncated := congrArg (BitVec.setWidth 32) eq
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] at truncated
    rw [truncated, BitVec.sub_self]
    rfl

theorem shifted_zero (s : Cpu) (r : GPR) :
    Cc.eval .e (shiftRight32 s r).flags = (high32 (s.regs.get r) == 0) := by
  change (Flags.shiftFlags .shr .q (s.regs.get r) (high32 (s.regs.get r)) 32 _ _ _ s.flags).zf = _
  unfold Flags.shiftFlags
  change Value.isZero .q (high32 (s.regs.get r)) = _
  simp [Value.isZero]

end Libp2p.Slot.X86_64
