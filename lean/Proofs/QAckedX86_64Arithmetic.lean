import Models.QAckedX86_64
import Reference.QAcked
import X86.Theorems

namespace Libp2p.QAcked.X86_64

open X86

variable [placement : Placement]

set_option linter.unusedSimpArgs false

def compared (s : Cpu) : Cpu := step instructions[21]! s
def selected (s : Cpu) : Cpu := step instructions[22]! (compared s)
def subtracted (s : Cpu) : Cpu := step instructions[23]! (selected s)

omit placement in
private theorem mask (a : Val) : a &&& 0xffffffffffffffff#64 = a := BitVec.and_allOnes

theorem compared_effect (s : Cpu) (live : s.ms = none) :
    compared s = (s.setFlags (Flags.sub .q s.regs.rdx s.regs.rcx s.flags)).setRip (s.rip + 3#64) := by
  change step ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩ s = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask, Regs.get, mask]

omit placement in
private theorem above (count flight : Val) (flags : Flags) :
    Cc.eval .a (Flags.sub .q count flight flags) = decide (flight.toNat < count.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult,
    Value.uval, Value.isZero, Value.trunc, Size.mask, mask]
  by_cases small : count.toNat < flight.toNat
  · have ge : ¬flight.toNat < count.toNat := by omega
    simp [small, ge]
  · by_cases equal : count = flight
    · subst flight
      simp
    · have unequal : count.toNat ≠ flight.toNat := fun same => equal (BitVec.eq_of_toNat_eq same)
      have large : flight.toNat < count.toNat := by omega
      have subNonzero : count - flight ≠ 0#64 := by
        intro zero
        apply equal
        have eq := congrArg (fun a => a + flight) zero
        simpa [BitVec.sub_add_cancel] using eq
      simp [small, large, subNonzero]

theorem selected_effect (s : Cpu) (live : s.ms = none) :
    selected s = (((compared s).setReg .q .rdx
      (if s.regs.rcx.toNat < s.regs.rdx.toNat then s.regs.rcx else s.regs.rdx)).setRip ((compared s).rip + 4#64)) := by
  change step ⟨.cmov .a .q .rdx (.reg .rcx), 4⟩ (compared s) = _
  rw [compared_effect s live]
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg,
    Value.trunc, Size.mask, Regs.get, mask, Cpu.setFlags, Cpu.setRip, above]

omit placement in
private theorem clamped (flight count : Val) :
    flight - (if flight.toNat < count.toNat then flight else count) = remainingWord flight count := by
  rw [← subtract_clamped flight count]
  by_cases smaller : flight.toNat < count.toNat
  · have notLess : ¬count.toNat < flight.toNat := by omega
    simp [smaller, notLess]
  · by_cases smaller' : count.toNat < flight.toNat
    · simp [smaller, smaller']
    · have equal : flight = count := BitVec.eq_of_toNat_eq (by omega)
      simp [smaller, smaller', equal]

theorem subtracted_effect (s : Cpu) (live : s.ms = none) :
    subtracted s = ((selected s).setFlags
      (Flags.sub .q (selected s).regs.rcx (selected s).regs.rdx (selected s).flags)
      |>.setReg .q .rcx (remainingWord s.regs.rcx s.regs.rdx)
      |>.setRip ((selected s).rip + 3#64)) := by
  change step ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩ (selected s) = _
  rw [selected_effect s live, compared_effect s live]
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Value.trunc, Size.mask,
    Regs.get, Regs.set, mask, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Flags.subResult,
    Value.writeView, clamped]

theorem subtracted_value (s : Cpu) (live : s.ms = none) :
    (subtracted s).regs.rcx = remainingWord s.regs.rcx s.regs.rdx := by
  change (step ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩ (selected s)).regs.rcx = _
  rw [selected_effect s live, compared_effect s live]
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Value.trunc, Size.mask,
    Regs.get, Regs.set, mask, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Flags.subResult,
    Value.writeView, clamped]

end Libp2p.QAcked.X86_64
