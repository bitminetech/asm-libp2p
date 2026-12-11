import Proofs.BackoffSecs
import X86.Theorems
import Models.BackoffSecsX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.BackoffSecs.X86_64

open X86
open Libp2p.ShellSize.X86_64 (multiplied imul_low mov_load mov_store mov_reg mov_imm add_reg zero_reg32 return_step)

def shifted (s : Cpu) (r : GPR) (n : Nat) : Cpu :=
  let v := s.regs.get r
  let next := v >>> n
  { s with regs := s.regs.set r next
           flags := Flags.shiftFlags .shr .q v next n
             (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
             (s.oracle.bits (s.oracle.cursor + 2)) s.flags
           oracle := { s.oracle with cursor := s.oracle.cursor + 3 }
           rip := s.rip + 4 }

def wide (s : Cpu) : Cpu :=
  let a := s.regs.rax
  let b := s.regs.rcx
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  ((s₄.setFlags (Flags.mulFlags (Value.mulOverflow .q a b) sf zf af pf s.flags))
    |>.setMdPair .q (a * b) (highProduct a b)).setRip (s.rip + 3)

def zeroStatus (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0)
    |>.setRip (s.rip + 2)

def effect (i : Fin 14) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .r8 (s.mem.readSize .q s.regs.rdi)).setRip (s.rip + 3)
  | 1 => (s.setReg .q .rax s.regs.r8).setRip (s.rip + 3)
  | 2 => shifted s .rax 3
  | 3 => (s.setReg .q .rcx (BitVec.ofNat 64 reciprocal)).setRip (s.rip + 10)
  | 4 => wide s
  | 5 => shifted s .rdx 4
  | 6 => multiplied s .rcx s.regs.rdx 1000 7
  | 7 | 12 => zeroStatus s
  | 8 => (s.setFlags (Flags.sub .q s.regs.rcx s.regs.r8 s.flags)).setRip (s.rip + 3)
  | 9 => (s.setReg .b .rax (if s.flags.zf then 0 else 1)).setRip (s.rip + 3)
  | 10 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.rdx s.flags)).setReg .q .rax
    (s.regs.rax + s.regs.rdx)).setRip (s.rip + 3)
  | 11 => ({ s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax } : Cpu).setRip (s.rip + 3)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem shr_effect (s : Cpu) (r : GPR) (n : BitVec 8)
    (running : s.ms = none) (nr : n = 3 ∨ n = 4) :
    step ⟨.shift .shr .q (.reg r) (.imm8 n), 4⟩ s = shifted s r n.toNat := by
  rcases nr with rfl | rfl
  all_goals
    rw [X86.step_shift_reg_nonzero .shr .q r _ running (by decide)]
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [shifted, Cpu.getReg, Value.writeView, Value.trunc, Size.mask, Flags.shiftCount, mask]

private theorem mulPair (a b : Val) : Value.mulPair .q a b = (a * b, highProduct a b) := by
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    simp [Value.mulPair, Value.uval, BitVec.toNat_mul]
  · apply BitVec.eq_of_toNat_eq
    have bound : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
      rw [← highProduct_value]
      exact (highProduct a b).isLt
    simp [Value.mulPair, Value.uval, highProduct_value, Nat.mod_eq_of_lt bound]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem instruction_effect (i : Fin 14) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 13 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩ s =
      (s.setReg .q .r8 (s.mem.readSize .q s.regs.rdi)).setRip (s.rip + 3)
    rw [mov_load _ _ _ _ _ running]
    have addr : s.regs.get .rdi + (0 : Val) = s.regs.rdi := BitVec.add_zero _
    rw [addr]
    rfl
  · exact mov_reg s .rax .r8 3 running
  · exact shr_effect s .rax 3 running (.inl rfl)
  · exact mov_imm s .q .rcx _ 10 running
  · change step ⟨.muldiv .mul .q (.reg .rcx), 3⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.getReg,
      Regs.get, mulPair, wide, effect, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Oracle.draw, Cpu.setMdPair]

  · exact shr_effect s .rdx 4 running (.inr rfl)
  · change step ⟨.imulr .q .rcx (.reg .rdx) (some 1000), 7⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.getReg,
      Regs.get, imul_low, multiplied, effect]
  · exact zero_reg32 s .rax 2 running
  · change step ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Regs.get, effect]
  · change step ⟨.setcc .ne (.reg .rax), 3⟩ s = _
    cases flag : s.flags.zf <;> simp [step, Cpu.stopped, running, Op.lockIllegal,
      Cpu.writeOperand, Cc.eval, effect, flag]
  · exact add_reg s .rax .rdx 3 running
  · change step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ s =
      ({ s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax } : Cpu).setRip (s.rip + 3)
    rw [mov_store _ _ _ _ _ running]
    have addr : s.regs.get .rsi + (0 : Val) = s.regs.rsi := BitVec.add_zero _
    rw [addr]
    rfl
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.BackoffSecs.X86_64
