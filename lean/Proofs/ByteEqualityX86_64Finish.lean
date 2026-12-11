import Proofs.ByteEqualityX86_64Loop
import Proofs.VarintLengthX86_64

namespace Libp2p.ByteEquality.X86_64

open X86

inductive ClearSite : Site → GPR → Nat → Prop where
  | initAcc : ClearSite 17 .r8 3
  | initByte : ClearSite 18 .r9 3
  | initResult : ClearSite 28 .rax 2
  | clearAcc : ClearSite 32 .r8 3
  | clearByte : ClearSite 33 .r9 3
  | clearResult : ClearSite 34 .rax 2

set_option linter.unusedSimpArgs false in
theorem clearEffect {i : Site} {reg : GPR} {size : Nat} (op : ClearSite i reg size)
    (s : Cpu) (live : s.ms = none) :
    let t := step instructions[i.val]! s
    t.rip = s.rip + BitVec.ofNat 64 size ∧ t.regs = s.regs.set reg 0 ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.flags = Flags.logic .d 0 s.undefBit.1 s.flags := by
  rw [show instructions[i.val]! = ⟨.bin .xor .d (.reg reg) (.reg reg), size⟩ by cases op <;> rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
    Value.writeView]

theorem clearStep {i next : Site} {reg : GPR} {size : Nat} {base : Val} {s : Cpu}
    (op : ClearSite i reg size) (nextSite : offsets[i.val] + size = offsets[next.val])
    (image : ImageLoaded base s.mem) (live : s.ms = none) (entry : s.rip = sitePC base i) :
    let t := step instructions[i.val]! s
    Run base [i] s t ∧ t.rip = sitePC base next ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = s.regs.set reg 0 ∧ t.flags = Flags.logic .d 0 s.undefBit.1 s.flags := by
  obtain ⟨pc, regs, mem, alive, flags⟩ := clearEffect op s live
  rw [entry, fallThrough base size nextSite] at pc
  exact ⟨single i image live entry, pc, alive, mem, regs, flags⟩

private theorem narrow_isZero (a : BitVec 8) :
    (a.setWidth 64 &&& 4294967295#64 &&& 4294967295#64 &&& 4294967295#64 == 0#64) = decide (a = 0#8) := by
  bv_decide

set_option linter.unusedSimpArgs false in
theorem testAcc (s : Cpu) (live : s.ms = none) (acc : BitVec 8)
    (known : s.regs.r8 = acc.zeroExtend 64) :
    let t := step instructions[29]! s
    t.rip = s.rip + 3 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.zf = decide (acc = 0#8) := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc, Size.mask, known]
  exact narrow_isZero acc

set_option linter.unusedSimpArgs false in
theorem setResultBit (s : Cpu) (live : s.ms = none) (cleared : s.regs.rax = 0#64) :
    let t := step instructions[30]! s
    t.rip = s.rip + 3 ∧ t.regs = { s.regs with rax := if s.flags.zf then 1 else 0 } ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.flags = s.flags := by
  by_cases zf : s.flags.zf = true <;>
    simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
      Cc.eval, cleared, zf]

set_option linter.unusedSimpArgs false in
theorem storeResult (s : Cpu) (live : s.ms = none) :
    let t := step instructions[31]! s
    t.rip = s.rip + 3 ∧ t.regs = s.regs ∧ t.mem = s.mem.writeSize .q s.regs.rcx s.regs.rax ∧
      t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.writeMem,
    Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask]
  rw [show s.regs.rax &&& 18446744073709551615#64 = s.regs.rax from BitVec.and_allOnes]

set_option linter.unusedSimpArgs false in
theorem rejectCode (s : Cpu) (live : s.ms = none) :
    let t := step instructions[36]! s
    t.rip = s.rip + 5#64 ∧ t.regs = { s.regs with rax := 1#64 } ∧
      t.mem = s.mem ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
    Value.trunc, Size.mask, Value.writeView]

theorem returnFetched {base : Val} {s : Cpu} (good : Bool)
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base (if good then 35 else 37))
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let site : Site := if good then 35 else 37
    ∃ t, Run base [site] s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.regs = { s.regs with rsp := s.regs.rsp + 8#64 } ∧ t.mem = s.mem ∧ t.ms = none := by
  let site : Site := if good then 35 else 37
  have op : instructions[site.val]! = ⟨.ret, 1⟩ := by cases good <;> rfl
  have effect := Libp2p.VarintLength.X86_64.return_effect s live target
  refine ⟨_, single site image live entry, ?_⟩
  change (step instructions[site.val]! s).rip = _ ∧ _
  rw [op]
  exact ⟨effect.1, effect.2.2.1, effect.2.1, effect.2.2.2⟩

theorem rejected {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base 36)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, Run base [36, 37] s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.regs = { s.regs with rax := 1#64, rsp := s.regs.rsp + 8#64 } ∧
      t.mem = s.mem ∧ t.ms = none := by
  let a := step instructions[36]! s
  obtain ⟨rip, regs, mem, running⟩ := rejectCode s live
  have atReturn : a.rip = sitePC base 37 := by
    rw [show a.rip = _ from rip, entry]
    exact fallThrough base 5 rfl
  have word : canonical (a.mem.readSize .q a.regs.rsp) = true := by
    rw [show a.mem = _ from mem, show a.regs = _ from regs]
    exact target
  obtain ⟨t, ret, returned, finalRegs, finalMem, finalLive⟩ :=
    returnFetched false (mem ▸ image) running atReturn word
  refine ⟨t, (single 36 image live entry).trans ret, ?_, ?_, finalMem.trans mem, finalLive⟩
  · rw [returned, show a.mem = _ from mem, show a.regs = _ from regs]
  · rw [finalRegs, show a.regs = _ from regs]

end Libp2p.ByteEquality.X86_64
