import Requirements.ShellSockaddrX86_64
import Models.VarintLengthX86_64Trace
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.ShellSockaddr.X86_64
open X86

set_option linter.unusedSimpArgs false

theorem load (s : Cpu) (size : Size) (dst base : GPR) (off : Val) (width : Nat) (live : s.ms = none) :
    step ⟨.mov size (.reg dst) (.mem {base := some base, disp := off}), width⟩ s =
      (s.setReg size dst (s.mem.readSize size (s.regs.get base + off))).setRip
        (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

theorem store (s : Cpu) (size : Size) (src base : GPR) (off : Val) (width : Nat) (live : s.ms = none) :
    step ⟨.mov size (.mem {base := some base, disp := off}) (.reg src), width⟩ s =
      ({s with mem := s.mem.writeSize size (s.regs.get base + off) (Value.trunc size (s.regs.get src))}).setRip
        (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Ea.addr, Ea.offset]

theorem storeImm (s : Cpu) (size : Size) (v : Val) (base : GPR) (off : Val)
    (width : Nat) (live : s.ms = none) :
    step ⟨.mov size (.mem {base := some base, disp := off}) (.imm v), width⟩ s =
      ({s with mem := s.mem.writeSize size (s.regs.get base + off) (Value.trunc size v)}).setRip
        (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset]

def rotatedPort (s : Cpu) : Cpu := step ⟨.rot .rol .w (.reg .r8) (.imm8 8), 5⟩ s

theorem rotate_facts (s : Cpu) (live : s.ms = none) :
    let t := rotatedPort s
    t.regs = s.regs.set .r8 (Value.writeView .w s.regs.r8 (Flags.rotResult .rol .w (Value.trunc .w s.regs.r8) s.flags.cf 8)) ∧
      t.rip = s.rip + 5 ∧ t.mem = s.mem ∧ t.ms = none ∧
      Libp2p.VarintLength.X86_64.ambient t = Libp2p.VarintLength.X86_64.ambient s ∧
      t.oracle.bits = s.oracle.bits := by
  simp [rotatedPort, step, Cpu.stopped, Op.lockIllegal, live, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set,
    Flags.rotMasked, Flags.rotReduced, Libp2p.VarintLength.X86_64.ambient]

theorem rotate_port (v : Val) (cf : Bool) :
    Value.trunc .w (Value.writeView .w v (Flags.rotResult .rol .w (Value.trunc .w v) cf 8)) =
      (networkPort v).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have mask (j : Nat) (fit : j < 64) : (65535 : Val).getLsbD j = decide (j < 16) := by
    have byIndex : ∀ k : Fin 64, (65535 : Val).getLsbD k.val = decide (k.val < 16) := by decide +kernel
    exact byIndex ⟨j, fit⟩
  have upper (j : Nat) (fit : j < 64) : (~~~(65535 : Val)).getLsbD j = decide (16 ≤ j) := by
    have byIndex : ∀ k : Fin 64, (~~~(65535 : Val)).getLsbD k.val = decide (16 ≤ k.val) := by decide +kernel
    exact byIndex ⟨j, fit⟩
  have cases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i := by omega
  rcases cases with small | middle | high
  all_goals
    simp only [Value.trunc, Value.writeView, Flags.rotResult, Size.bits, Size.mask, networkPort,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  · simp only [show 16 - 8 = 8 by decide]
    simp only [mask i bound, mask (8 + i) (by omega), upper i bound]
    simp [small, show i < 16 by omega, show i + 8 < 16 by omega, bound,
      show ¬16 ≤ i by omega, Nat.add_comm 8 i]
  · simp only [show 16 - 8 = 8 by decide]
    simp only [mask i bound, mask (i - 8) (by omega), mask (8 + i) (by omega), upper i bound]
    simp [show ¬i < 8 by omega, middle.2, show ¬i + 8 < 16 by omega, bound,
      show ¬16 ≤ i by omega, show i - 8 < 8 by omega, show i - 8 < 16 by omega, Nat.add_comm 8 i]
  · simp only [show 16 - 8 = 8 by decide]
    simp only [mask i bound]
    simp [show ¬i < 8 by omega, show ¬i < 16 by omega, bound, show ¬i - 8 < 8 by omega]

theorem cmp_zero (s : Cpu) (r : GPR) (v : Val) (len : Nat) :
    Cc.eval .e (Libp2p.ShellSize.X86_64.compare s r v len).flags = (s.regs.get r == v) := by
  change Value.isZero .q (Flags.subResult .q (s.regs.get r) v) = _
  apply Bool.eq_iff_iff.mpr
  simp [Value.isZero, Flags.subResult, Value.trunc_q, BitVec.sub_eq_iff_eq_add]

end Libp2p.ShellSockaddr.X86_64
