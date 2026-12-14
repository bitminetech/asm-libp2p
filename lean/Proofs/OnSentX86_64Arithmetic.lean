import Proofs.OnSentX86_64Return

namespace Libp2p.OnSent.X86_64

open X86

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

private theorem full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem cmp_effect (t : Cpu) (running : t.ms = none) :
    let u := step ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩ t
    u.regs = t.regs ∧ u.mem = t.mem ∧ u.rip = t.rip + 3#64 ∧ u.ms = none ∧
      u.flags = Flags.sub .q t.regs.rdx t.regs.rcx t.flags := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask, full]

theorem cmov_effect (t : Cpu) (running : t.ms = none) :
    let u := step ⟨.cmov .a .q .rdx (.reg .rcx), 4⟩ t
    u.regs = t.regs.set .rdx (if Cc.a.eval t.flags then t.regs.rcx else t.regs.rdx) ∧
      u.mem = t.mem ∧ u.rip = t.rip + 4#64 ∧ u.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.getReg, Cpu.readOperand, Cpu.setReg,
    Cpu.setRip, Regs.get, Value.trunc, Size.mask, Value.writeView, full]

theorem sub_effect (t : Cpu) (running : t.ms = none) :
    let u := step ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩ t
    u.regs = t.regs.set .rcx (t.regs.rcx - t.regs.rdx) ∧
    u.mem = t.mem ∧ u.rip = t.rip + 3#64 ∧ u.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, full]

theorem add_effect (t : Cpu) (running : t.ms = none) :
    let u := step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ t
    u.regs = t.regs.set .rax (t.regs.rax + t.mem.readSize .q (t.regs.rsp + 32#64)) ∧
    u.mem = t.mem ∧ u.rip = t.rip + 5#64 ∧ u.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.add, Flags.addResult, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView,
    Value.trunc, Size.mask, full]

theorem store_effect (t : Cpu) (running : t.ms = none) :
    let u := step ⟨.mov .q (.mem {base := some .rax, disp := 144}) (.reg .rcx), 7⟩ t
    u.regs = t.regs ∧ u.mem = t.mem.writeSize .q (t.regs.rax + 144#64) t.regs.rcx ∧
    u.rip = t.rip + 7#64 ∧ u.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr,
    Ea.offset, Regs.get, Value.trunc, Size.mask, full]

theorem subtract_choice (old sent : Val) (flags : Flags) :
    old - (if Cc.a.eval (Flags.sub .q sent old flags) then old else sent) = subtract old sent := by
  have cond : Cc.a.eval (Flags.sub .q sent old flags) = decide (old.toNat < sent.toNat) := by
    simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Flags.subCF, Value.isZero, Value.uval,
      Value.trunc, Size.mask, full]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    have zero : sent - old = 0#64 ↔ sent = old := by
      constructor
      · intro same
        have after := congrArg (fun v => v + old) same
        simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using after
      · intro h
        rw [h, BitVec.sub_self]
    have z : (sent - old == 0#64) = decide (sent = old) :=
      Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq]; exact zero)
    have mask (v : Val) : v &&& 18446744073709551615 = v := BitVec.and_allOnes
    simp only [mask]
    change (¬sent.toNat < old.toNat) ∧ (sent - old == 0#64) = false ↔ _
    rw [z]
    simp only [decide_eq_false_iff_not]
    rw [← BitVec.toNat_inj]
    omega
  rw [cond, subtract_eq_clamp]
  by_cases lt : old.toNat < sent.toNat
  · simp [lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]
  · by_cases gt : sent.toNat < old.toNat
    · simp [lt, gt]
    · have eq : old = sent := BitVec.toNat_inj.mp (by omega)
      simp [lt, gt, eq]

end Libp2p.OnSent.X86_64
