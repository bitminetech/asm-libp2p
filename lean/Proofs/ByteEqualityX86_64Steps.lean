import Models.ByteEqualityX86_64
import Proofs.CopyX86_64Steps
import Proofs.ByteEquality

namespace Libp2p.ByteEquality.X86_64

open X86

private theorem and_full (v : BitVec 64) :
    v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem Run.trans {base : Val} {s t u : Cpu} {left right : List Site}
    (first : Run base left s t) (rest : Run base right t u) :
    Run base (left ++ right) s u := by
  induction first with
  | refl => exact rest
  | next one _ ih => exact .next one (ih rest)

theorem single {base : Val} {s : Cpu} (site : Site) (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base site) :
    Run base [site] s (step instructions[site.val]! s) :=
  .next (.exec pc live (fetch_site base s site.val site.isLt image pc)) (.refl _)

set_option linter.unusedSimpArgs false in
theorem readLeft (s : Cpu) (live : s.ms = none) :
    let t := step instructions[21]! s
    t.regs = { s.regs with r9 := (s.mem.read s.regs.rsi).zeroExtend 64 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 4 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem,
    Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView,
    Mem.readSize, Mem.readN, Value.zext]
  have kernel : ∀ a : BitVec 8, a.setWidth 64 &&& 255#64 &&& 4294967295#64 = a.setWidth 64 := by
    decide +kernel
  exact kernel _

private theorem narrow_xor (a b : BitVec 8) :
    a.setWidth 64 &&& 18446744073709551360#64 |||
      (((a.setWidth 64 &&& 255#64) ^^^ b.setWidth 64) &&& 255#64 &&& 255#64) =
      a.setWidth 64 ^^^ b.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth]
  by_cases low : i < 8
  · have masks : (255#64).getLsbD i = true ∧ (18446744073709551360#64).getLsbD i = false ∧
        (4294967295#64).getLsbD i = true := by
      have all : ∀ j : Fin 8, (255#64).getLsbD j.val = true ∧
          (18446744073709551360#64).getLsbD j.val = false ∧ (4294967295#64).getLsbD j.val = true := by
        decide +kernel
      exact all ⟨i, low⟩
    simp [low, masks.1, masks.2.1]
  · simp [BitVec.getLsbD_of_ge a i (Nat.le_of_not_gt low),
      BitVec.getLsbD_of_ge b i (Nat.le_of_not_gt low)]

set_option linter.unusedSimpArgs false in
theorem xorRight (s : Cpu) (live : s.ms = none) (left : s.regs.r9 = (s.mem.read s.regs.rsi).zeroExtend 64) :
    let t := step instructions[22]! s
    t.regs = { s.regs with r9 := ((s.mem.read s.regs.rsi) ^^^ (s.mem.read s.regs.rdx)).zeroExtend 64 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView,
    Mem.readSize, Mem.readN, left]
  exact narrow_xor _ _

private theorem narrow_or (a b : BitVec 8) :
    ((a.setWidth 64 &&& 4294967295#64) ||| (b.setWidth 64 &&& 4294967295#64)) &&&
      4294967295#64 &&& 4294967295#64 = a.setWidth 64 ||| b.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases low : i < 8
  · have masks : (255#64).getLsbD i = true ∧ (18446744073709551360#64).getLsbD i = false ∧
        (4294967295#64).getLsbD i = true := by
      have all : ∀ j : Fin 8, (255#64).getLsbD j.val = true ∧
          (18446744073709551360#64).getLsbD j.val = false ∧ (4294967295#64).getLsbD j.val = true := by
        decide +kernel
      exact all ⟨i, low⟩
    simp [low, masks.2.2]
  · simp [BitVec.getLsbD_of_ge a i (Nat.le_of_not_gt low),
      BitVec.getLsbD_of_ge b i (Nat.le_of_not_gt low)]

set_option linter.unusedSimpArgs false in
theorem accumulate (s : Cpu) (live : s.ms = none) (a b : BitVec 8)
    (old : s.regs.r8 = a.zeroExtend 64) (new : s.regs.r9 = b.zeroExtend 64) :
    let t := step instructions[23]! s
    t.regs = { s.regs with r8 := (a ||| b).zeroExtend 64 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, old, new]
  exact narrow_or a b

set_option linter.unusedSimpArgs false in
theorem advanceLeft (s : Cpu) (running : s.ms = none) :
    let t := step instructions[24]! s
    t.regs = { s.regs with rsi := s.regs.rsi + 1 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem advanceRight (s : Cpu) (running : s.ms = none) :
    let t := step instructions[25]! s
    t.regs = { s.regs with rdx := s.regs.rdx + 1 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem recedeCount (s : Cpu) (running : s.ms = none) :
    let t := step instructions[26]! s
    t.regs = { s.regs with r10 := s.regs.r10 - 1 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

end Libp2p.ByteEquality.X86_64
