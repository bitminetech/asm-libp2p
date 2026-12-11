import Models.CopyX86_64
import Proofs.Copy
import Proofs.VarintPutX86_64

namespace Libp2p.Copy.X86_64

open X86

private theorem and_full (v : BitVec 64) :
    v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
theorem copyWord (s : Cpu) (running : s.ms = none) :
    let before := s.mem.readSize .q s.regs.rsi
    let after := step instructions[35]! (step instructions[34]! s)
    after.mem = s.mem.writeSize .q s.regs.rdx before ∧
    after.regs = { s.regs with rcx := before } ∧
    after.rip = s.rip + 6 ∧ after.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.writeMem,
    Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView,
    and_full, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem copyByte (s : Cpu) (running : s.ms = none) :
    let before := s.mem.readSize .b s.regs.rsi
    let after := step instructions[43]! (step instructions[42]! s)
    after.mem = s.mem.writeSize .b s.regs.rdx (Value.trunc .b (Value.writeView .b s.regs.rcx before)) ∧
    after.regs = { s.regs with rcx := Value.writeView .b s.regs.rcx before } ∧
    after.rip = s.rip + 4 ∧ after.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.writeMem,
    Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView,
    and_full, BitVec.add_assoc]

private theorem byteView (old : Val) (byte : BitVec 8) :
    (Value.writeView .b old (byte.setWidth 64)).truncate 8 = byte := by
  simp [Value.writeView, Value.trunc, Size.mask, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_or, BitVec.setWidth_and]
  exact BitVec.and_allOnes

theorem copyByte_memory (s : Cpu) (running : s.ms = none) :
    (step instructions[43]! (step instructions[42]! s)).mem =
      s.mem.write s.regs.rdx (s.mem.read s.regs.rsi) := by
  rw [(copyByte s running).1, Libp2p.VarintPut.X86_64.write_byte]
  simpa [Mem.readSize, Mem.readN, Size.bytes] using
    congrArg (s.mem.write s.regs.rdx) (byteView s.regs.rcx (s.mem.read s.regs.rsi))

set_option linter.unusedSimpArgs false in
theorem addWordSource (s : Cpu) (running : s.ms = none) :
    let t := step instructions[36]! s
    t.regs = { s.regs with rsi := s.regs.rsi + 8 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 4 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem addWordDestination (s : Cpu) (running : s.ms = none) :
    let t := step instructions[37]! s
    t.regs = { s.regs with rdx := s.regs.rdx + 8 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 4 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem decrementWords (s : Cpu) (running : s.ms = none) :
    let t := step instructions[38]! s
    t.regs = { s.regs with r10 := s.regs.r10 - 8 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 4 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem incrementByteSource (s : Cpu) (running : s.ms = none) :
    let t := step instructions[44]! s
    t.regs = { s.regs with rsi := s.regs.rsi + 1 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem incrementByteDestination (s : Cpu) (running : s.ms = none) :
    let t := step instructions[45]! s
    t.regs = { s.regs with rdx := s.regs.rdx + 1 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

set_option linter.unusedSimpArgs false in
theorem decrementBytes (s : Cpu) (running : s.ms = none) :
    let t := step instructions[46]! s
    t.regs = { s.regs with r10 := s.regs.r10 - 1 } ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full,
    Flags.addResult, Flags.subResult]

end Libp2p.Copy.X86_64

namespace Libp2p.Copy.X86_64

open X86

abbrev Site := Fin 54

def replay (sites : List Site) (s : Cpu) : Cpu :=
  sites.foldl (fun before site => step instructions[site.val]! before) s

def wordBody : List Site := [34, 35, 36, 37, 38, 39]
def byteBody : List Site := [42, 43, 44, 45, 46, 47]

theorem jumpBack (s : Cpu) (site : Site) (displacement : Val)
    (instruction : instructions[site.val]! = ⟨.jmp (.rel displacement), 2⟩)
    (running : s.ms = none) (valid : canonical (s.rip + 2#64 + displacement) = true) :
    let t := step instructions[site.val]! s
    t.rip = s.rip + 2#64 + displacement ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  dsimp only
  rw [instruction]
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, valid]

theorem wordBody_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip - 6#64) = true) :
    let t := replay wordBody s
    t.rip = s.rip - 6#64 ∧ t.ms = none ∧
      t.mem = s.mem.writeSize .q s.regs.rdx (s.mem.readSize .q s.regs.rsi) ∧
      t.regs = { s.regs with
        rcx := s.mem.readSize .q s.regs.rsi
        rsi := s.regs.rsi + 8
        rdx := s.regs.rdx + 8
        r10 := s.regs.r10 - 8 } := by
  let a := step instructions[35]! (step instructions[34]! s)
  let b := step instructions[36]! a
  let c := step instructions[37]! b
  let d := step instructions[38]! c
  obtain ⟨am, ar, ap, al⟩ := copyWord s running
  obtain ⟨br, bm, bp, bl⟩ := addWordSource a al
  obtain ⟨cr, cm, cp, cl⟩ := addWordDestination b bl
  obtain ⟨dr, dm, dp, dl⟩ := decrementWords c cl
  have dst : d.rip + 2#64 + (-26#64) = s.rip - 6#64 := by
    rw [show d.rip = _ from dp, show c.rip = _ from cp, show b.rip = _ from bp,
      show a.rip = _ from ap]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  obtain ⟨ep, er, em, el⟩ := jumpBack d 39 (-26#64) rfl dl (dst.symm ▸ target)
  change (step instructions[39]! d).rip = s.rip - 6#64 ∧ _ ∧ _ ∧ _
  refine ⟨ep.trans dst, el, em.trans (dm.trans (cm.trans (bm.trans am))), er.trans ?_⟩
  rw [show d.regs = _ from dr, show c.regs = _ from cr, show b.regs = _ from br,
    show a.regs = _ from ar]

theorem byteBody_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip - 5#64) = true) :
    let t := replay byteBody s
    t.rip = s.rip - 5#64 ∧ t.ms = none ∧
      t.mem = s.mem.write s.regs.rdx (s.mem.read s.regs.rsi) ∧
      t.regs = { s.regs with
        rcx := Value.writeView .b s.regs.rcx (s.mem.readSize .b s.regs.rsi)
        rsi := s.regs.rsi + 1
        rdx := s.regs.rdx + 1
        r10 := s.regs.r10 - 1 } := by
  let a := step instructions[43]! (step instructions[42]! s)
  let b := step instructions[44]! a
  let c := step instructions[45]! b
  let d := step instructions[46]! c
  obtain ⟨_, ar, ap, al⟩ := copyByte s running
  have am := copyByte_memory s running
  obtain ⟨br, bm, bp, bl⟩ := incrementByteSource a al
  obtain ⟨cr, cm, cp, cl⟩ := incrementByteDestination b bl
  obtain ⟨dr, dm, dp, dl⟩ := decrementBytes c cl
  have dst : d.rip + 2#64 + (-20#64) = s.rip - 5#64 := by
    rw [show d.rip = _ from dp, show c.rip = _ from cp, show b.rip = _ from bp,
      show a.rip = _ from ap]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  obtain ⟨ep, er, em, el⟩ := jumpBack d 47 (-20#64) rfl dl (dst.symm ▸ target)
  change (step instructions[47]! d).rip = s.rip - 5#64 ∧ _ ∧ _ ∧ _
  refine ⟨ep.trans dst, el, em.trans (dm.trans (cm.trans (bm.trans am))), er.trans ?_⟩
  rw [show d.regs = _ from dr, show c.regs = _ from cr, show b.regs = _ from br,
    show a.regs = _ from ar]

end Libp2p.Copy.X86_64
