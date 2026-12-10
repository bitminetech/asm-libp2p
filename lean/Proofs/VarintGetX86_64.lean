import Models.VarintGetX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.VarintGet.X86_64

open X86

theorem load_prefix (s : Cpu) (running : s.ms = none) :
    step ⟨.movx .zero .d .b .r10 (.mem {base := some .rdi, index := some .r9}), 5⟩ s =
      (s.setReg .d .r10 (Value.trunc .b (s.mem.readSize .b (s.regs.get .rdi + s.regs.get .r9)))).setRip
        (s.rip + 5) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.readMem,
    Ea.addr, Ea.offset, Value.zext, Scale.toVal]

theorem compare_extent (s : Cpu) (running : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r9) (.reg .rsi), 3⟩ s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).setRip
        (s.rip + 3) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg]

theorem branch_extent (flags : Flags) (index extent : Val) :
    Cc.eval .ae (Flags.sub .q index extent flags) = decide (extent.toNat ≤ index.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Value.uval, ShellSize.X86_64.trunc_quad,
    Bool.not_eq_eq_eq_not]
  apply Bool.eq_iff_iff.mpr
  simp

end Libp2p.VarintGet.X86_64
