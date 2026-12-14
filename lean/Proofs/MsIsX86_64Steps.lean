import Requirements.MsIsX86_64
import Proofs.QCloseX86_64Steps

namespace Libp2p.MsIs.X86_64

open X86
open MplexHeader (Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000

theorem image_agree {base : Val} {m n : Mem} (agreement : Agree m n base image.length)
    (loaded : HasImage base n) : HasImage base m := by
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i inside
  rw [agreement _ ⟨i, List.mem_range.mp inside, rfl⟩]

private theorem and_full (v : Val) :
    v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem subtractStack (s : Cpu) (live : s.ms = none) :
    let t := step instructions[0]! s
    t.regs = {s.regs with rsp := job s} ∧ t.mem = s.mem ∧
    t.rip = s.rip + 4 ∧ t.ms = none := by
  rw [show instructions[0]! = (⟨.bin .sub .q (.reg .rsp) (.imm 56#64), 4⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
    and_full, job]

theorem zeroResult (s : Cpu) (live : s.ms = none) :
    let t := step instructions[2]! s
    t.regs = s.regs ∧ t.mem = s.mem.writeSize .q s.regs.rcx 0 ∧
    t.rip = s.rip + 7 ∧ t.ms = none := by
  rw [show instructions[2]! = (⟨.mov .q (.mem {base := some .rcx}) (.imm 0), 7⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get]

theorem effectiveAddress (s : Cpu) (live : s.ms = none) (dst src : GPR) (disp : Val)
    (width : Nat) :
    let t := step ⟨.lea .q dst {base := some src, disp}, width⟩ s
    t.regs = s.regs.set dst (s.regs.get src + disp) ∧
    t.mem = s.mem ∧ t.rip = s.rip + BitVec.ofNat 64 width ∧ t.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Value.writeView]

theorem subtractHeader (s : Cpu) (live : s.ms = none) :
    let t := step instructions[7]! s
    t.regs = {s.regs with r10 := s.regs.r10 - s.regs.r9} ∧ t.mem = s.mem ∧
    t.rip = s.rip + 3 ∧ t.ms = none := by
  rw [show instructions[7]! = (⟨.bin .sub .q (.reg .r10) (.reg .r9), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
    and_full]

theorem compareLength (s : Cpu) (live : s.ms = none) :
    let t := step instructions[3]! s
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.rip = s.rip + 7 ∧ t.ms = none ∧
      t.flags.cf = decide (s.regs.r8.toNat < maximumComparedBytes) ∧
      t.flags.zf = (s.regs.r8 == 128#64) := by
  rw [show instructions[3]! = (⟨.bin .cmp .q (.reg .r8) (.imm 128#64), 7⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.sub, Flags.subCF, Flags.fromResult,
    Flags.subResult, Value.isZero, Value.uval, Value.trunc, Size.mask, and_full,
    maximumComparedBytes]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

theorem branchLength (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 66#64) = true) :
    let t := step instructions[4]! s
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.rip = (if !s.flags.cf && !s.flags.zf then s.rip + 66 else s.rip + 2) := by
  rw [show instructions[4]! = (⟨.jcc .a 64#64, 2⟩ : Instr) from rfl]
  cases cf : s.flags.cf <;> cases zf : s.flags.zf <;>
    simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setRip, Cpu.setRipChecked,
      Cc.eval, BitVec.add_assoc, cf, zf, target]

theorem aboveMaximum (length : Val) :
    (!decide (length.toNat < maximumComparedBytes) && !(length == 128#64)) =
      decide (maximumComparedBytes < length.toNat) := by
  have eq : (length == 128#64) = decide (length.toNat = maximumComparedBytes) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    change length = 128#64 ↔ length.toNat = (128#64 : Val).toNat
    exact BitVec.toNat_inj.symm
  rw [eq]
  by_cases lt : length.toNat < maximumComparedBytes
  · simp [lt, show ¬ maximumComparedBytes < length.toNat by omega]
  · by_cases same : length.toNat = maximumComparedBytes
    · simp [lt, same]
    · simp [lt, same, show maximumComparedBytes < length.toNat by omega]

end Libp2p.MsIs.X86_64
