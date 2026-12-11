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
  bv_decide

private theorem narrow_xor (a b : BitVec 8) :
    a.setWidth 64 &&& 18446744073709551360#64 |||
      (((a.setWidth 64 &&& 255#64) ^^^ b.setWidth 64) &&& 255#64 &&& 255#64) =
      a.setWidth 64 ^^^ b.setWidth 64 := by
  bv_decide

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

end Libp2p.ByteEquality.X86_64
