import Proofs.CopyX86_64Finish

namespace Libp2p.Copy.X86_64

open X86

inductive DescriptorLoad : Site → GPR → Val → Nat → Prop where
  | count : DescriptorLoad 0 .r10 40 4
  | destination : DescriptorLoad 1 .r11 32 4
  | stateExtent : DescriptorLoad 2 .rax 16 4
  | source : DescriptorLoad 8 .r9 24 4
  | sourceExtent : DescriptorLoad 9 .rax 8 4
  | mode : DescriptorLoad 10 .rcx 0 3
  | sameExtent : DescriptorLoad 24 .rax 16 4

private theorem and_full (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
theorem descriptorEffect {i : Site} {reg : GPR} {offset : Val} {size : Nat}
    (load : DescriptorLoad i reg offset size) (s : Cpu) (live : s.ms = none) :
    let t := step instructions[i.val]! s
    t.regs = s.regs.set reg (s.mem.readSize .q (s.regs.rdi + offset)) ∧
      t.rip = s.rip + BitVec.ofNat 64 size ∧ t.mem = s.mem ∧ t.ms = none := by
  have op : instructions[i.val]! = ⟨.mov .q (.reg reg) (.mem {base := some .rdi, disp := offset}), size⟩ := by
    cases load <;> rfl
  rw [op]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.setRip, Regs.get,
    Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView, and_full]

theorem fallThrough {a b : Site} (base : Val) (size : Nat)
    (delta : offsets[a.val] + size = offsets[b.val]) :
    sitePC base a + BitVec.ofNat 64 size = sitePC base b := by
  simp only [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, delta]

theorem descriptorStep {i next : Site} {reg : GPR} {offset : Val} {size : Nat} {base : Val} {s : Cpu}
    (load : DescriptorLoad i reg offset size)
    (nextSite : offsets[i.val] + size = offsets[next.val])
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base i) :
    let t := step instructions[i.val]! s
    Run base [i] s t ∧ t.rip = sitePC base next ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = s.regs.set reg (s.mem.readSize .q (s.regs.rdi + offset)) := by
  obtain ⟨regs, rip, mem, running⟩ := descriptorEffect load s live
  have atNext : s.rip + BitVec.ofNat 64 size = sitePC base next := by
    rw [pc, fallThrough base size nextSite]
  exact ⟨fetchStep i image live pc, rip.trans atNext, running, mem, regs⟩

inductive Compare : Site → GPR → Operand → Nat → Prop where
  | destinationOffset : Compare 3 .rax (.reg .r11) 3
  | destinationCount : Compare 6 .rax (.reg .r10) 3
  | mode : Compare 13 .rcx (.imm 1) 4
  | offsets : Compare 17 .r11 (.reg .r9) 3
  | gap : Compare 21 .r8 (.reg .r10) 3
  | sourceOffset : Compare 25 .rax (.reg .r9) 3
  | sourceCount : Compare 28 .rax (.reg .r10) 3

def operandValue (s : Cpu) (o : Operand) : Val := s.readOperand .q s.rip o

set_option linter.unusedSimpArgs false in
theorem compareEffect {i : Site} {reg : GPR} {right : Operand} {size : Nat}
    (cmp : Compare i reg right size) (s : Cpu) (live : s.ms = none) :
    let t := step instructions[i.val]! s
    let lhs := s.regs.get reg
    let rhs := operandValue s right
    t.rip = s.rip + BitVec.ofNat 64 size ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.cf = decide (lhs.toNat < rhs.toNat) ∧ t.flags.zf = (lhs == rhs) := by
  have op : instructions[i.val]! = ⟨.bin .cmp .q (.reg reg) right, size⟩ := by cases cmp <;> rfl
  rw [op]
  cases cmp <;> simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.sub, Flags.subCF,
    Flags.fromResult, Flags.subResult, Value.isZero, Value.uval, Value.trunc, Size.mask, and_full,
    operandValue] <;>
      apply Bool.eq_iff_iff.mpr <;>
      simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

inductive RegisterTest : Site → GPR → Prop where
  | mode : RegisterTest 11 .rcx
  | extent : RegisterTest 15 .rax

set_option linter.unusedSimpArgs false in
theorem testEffect {i : Site} {reg : GPR} (test : RegisterTest i reg) (s : Cpu) (live : s.ms = none) :
    let t := step instructions[i.val]! s
    t.rip = s.rip + 3 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.zf = (s.regs.get reg == 0) := by
  have op : instructions[i.val]! = ⟨.bin .test .q (.reg reg) (.reg reg), 3⟩ := by
    cases test <;> rfl
  rw [op]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc, Size.mask, and_full]

inductive Branch : Site → Site → Site → Cc → Val → Prop where
  | destinationOffset : Branch 4 50 5 .b 126
  | destinationCount : Branch 7 50 8 .b 118
  | separate : Branch 12 25 13 .e 34
  | badMode : Branch 14 52 15 .ne 102
  | nonempty : Branch 16 52 17 .ne 97
  | ordered : Branch 18 23 19 .be 11
  | overlap : Branch 22 52 23 .b 81
  | sourceOffset : Branch 26 50 27 .b 63
  | sourceCount : Branch 29 50 30 .b 55

theorem branchOpcode {i target next : Site} {cc : Cc} {disp : Val} (branch : Branch i target next cc disp) :
    instructions[i.val]! = ⟨.jcc cc disp, 2⟩ := by cases branch <;> rfl

theorem branchStep {i target next : Site} {cc : Cc} {disp base : Val} {s : Cpu}
    (branch : Branch i target next cc disp) (image : ImageLoaded base s.mem)
    (live : s.ms = none) (entry : s.rip = sitePC base i)
    (canonicalTarget : canonical (sitePC base target) = true) :
    let t := step instructions[i.val]! s
    Run base [i] s t ∧ t.rip = sitePC base (if Cc.eval cc s.flags then target else next) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  have destination : s.rip + 2#64 + disp = sitePC base target := by
    rw [entry]
    cases branch <;> simp only [sitePC, BitVec.add_assoc] <;> rfl
  have nextSite : s.rip + 2#64 = sitePC base next := by
    rw [entry]
    cases branch <;> simp only [sitePC, BitVec.add_assoc] <;> rfl
  have noLock : (Op.jcc cc disp).lockIllegal = false := rfl
  refine ⟨fetchStep i image live entry, ?_⟩
  rw [branchOpcode branch]
  by_cases taken : Cc.eval cc s.flags = true
  · have effect : step ⟨.jcc cc disp, 2⟩ s = s.setRip (sitePC base target) := by
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, taken, if_true]
      change s.setRipChecked (s.rip + 2#64 + disp) = _
      rw [destination]
      simp [Cpu.setRipChecked, Cpu.setRip, canonicalTarget]
    rw [effect, if_pos taken]
    exact ⟨rfl, rfl, rfl, live⟩
  · have effect : step ⟨.jcc cc disp, 2⟩ s = s.setRip (sitePC base next) := by
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, taken, nextSite]
    rw [effect, if_neg taken]
    exact ⟨rfl, rfl, rfl, live⟩

inductive RegisterStep : Site → GPR → GPR → (Val → Val → Val) → Prop where
  | remainingDestination : RegisterStep 5 .rax .r11 (· - ·)
  | copyGap : RegisterStep 19 .r8 .r11 (fun _ new => new)
  | gap : RegisterStep 20 .r8 .r9 (· - ·)
  | within : RegisterStep 23 .rsi .rdx (fun _ new => new)
  | remainingSource : RegisterStep 27 .rax .r9 (· - ·)
  | formSource : RegisterStep 30 .rsi .r9 (· + ·)
  | formDestination : RegisterStep 31 .rdx .r11 (· + ·)

set_option linter.unusedSimpArgs false in
theorem registerEffect {i : Site} {dst src : GPR} {f : Val → Val → Val}
    (op : RegisterStep i dst src f) (s : Cpu) (live : s.ms = none) :
    let t := step instructions[i.val]! s
    t.rip = s.rip + 3 ∧ t.regs = s.regs.set dst (f (s.regs.get dst) (s.regs.get src)) ∧
      t.mem = s.mem ∧ t.ms = none := by
  have subEffect (left right : GPR) :
      let t := step ⟨.bin .sub .q (.reg left) (.reg right), 3⟩ s
      t.rip = s.rip + 3 ∧
        t.regs = s.regs.set left (s.regs.get left - s.regs.get right) ∧ t.mem = s.mem ∧ t.ms = none := by
    simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Flags.subResult,
      Value.trunc, Size.mask, Value.writeView, and_full]
  have addEffect (left right : GPR) :
      let t := step ⟨.bin .add .q (.reg left) (.reg right), 3⟩ s
      t.rip = s.rip + 3 ∧
        t.regs = s.regs.set left (s.regs.get left + s.regs.get right) ∧ t.mem = s.mem ∧ t.ms = none := by
    simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Flags.addResult,
      Value.trunc, Size.mask, Value.writeView, and_full]
  have movEffect (left right : GPR) :
      let t := step ⟨.mov .q (.reg left) (.reg right), 3⟩ s
      t.rip = s.rip + 3 ∧
        t.regs = s.regs.set left (s.regs.get right) ∧ t.mem = s.mem ∧ t.ms = none := by
    simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask, Value.writeView, and_full]
  cases op
  · exact subEffect .rax .r11
  · exact movEffect .r8 .r11
  · exact subEffect .r8 .r9
  · exact movEffect .rsi .rdx
  · exact subEffect .rax .r9
  · exact addEffect .rsi .r9
  · exact addEffect .rdx .r11

theorem registerStep {i next : Site} {dst src : GPR} {f : Val → Val → Val} {base : Val} {s : Cpu}
    (operation : RegisterStep i dst src f) (nextSite : offsets[i.val] + 3 = offsets[next.val])
    (image : ImageLoaded base s.mem) (live : s.ms = none) (entry : s.rip = sitePC base i) :
    let t := step instructions[i.val]! s
    Run base [i] s t ∧ t.rip = sitePC base next ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = s.regs.set dst (f (s.regs.get dst) (s.regs.get src)) := by
  obtain ⟨rip, regs, mem, running⟩ := registerEffect operation s live
  have atNext : s.rip + 3 = sitePC base next := by
    rw [entry]
    exact fallThrough base 3 nextSite
  exact ⟨fetchStep i image live entry, rip.trans atNext, running, mem, regs⟩

end Libp2p.Copy.X86_64
