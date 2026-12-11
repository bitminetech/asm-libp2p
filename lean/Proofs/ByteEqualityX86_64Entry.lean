import Proofs.ByteEqualityX86_64Steps
import Models.ByteEqualityX86_64Contract

namespace Libp2p.ByteEquality.X86_64

open X86

inductive DescriptorLoad : Site → GPR → Val → Nat → Prop where
  | leftExtent : DescriptorLoad 0 .r8 0 3
  | leftOffset : DescriptorLoad 1 .r9 8 4
  | count : DescriptorLoad 5 .r10 32 4
  | rightExtent : DescriptorLoad 9 .r8 16 4
  | rightOffset : DescriptorLoad 10 .r9 24 4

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
  exact ⟨single i image live pc, rip.trans atNext, running, mem, regs⟩

inductive Compare : Site → GPR → Operand → Nat → Prop where
  | leftOffset : Compare 2 .r8 (.reg .r9) 3
  | leftCount : Compare 6 .r8 (.reg .r10) 3
  | rightOffset : Compare 11 .r8 (.reg .r9) 3
  | rightCount : Compare 14 .r8 (.reg .r10) 3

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
  | byteCount : RegisterTest 19 .r10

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
  | leftOffset : Branch 3 36 4 .b 91
  | leftCount : Branch 7 36 8 .b 79
  | rightOffset : Branch 12 36 13 .b 63
  | rightCount : Branch 15 36 16 .b 55
  | byte : Branch 20 28 21 .e 21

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
  refine ⟨single i image live entry, ?_⟩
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
  | leftRemaining : RegisterStep 4 .r8 .r9 (· - ·)
  | leftBase : RegisterStep 8 .rsi .r9 (· + ·)
  | rightRemaining : RegisterStep 13 .r8 .r9 (· - ·)
  | rightBase : RegisterStep 16 .rdx .r9 (· + ·)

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
  cases op
  · exact subEffect .r8 .r9
  · exact addEffect .rsi .r9
  · exact subEffect .r8 .r9
  · exact addEffect .rdx .r9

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
  exact ⟨single i image live entry, rip.trans atNext, running, mem, regs⟩

inductive CompareBranch : Site → Site → Site → Site → GPR → Operand → Nat → Val → Prop where
  | leftOffset : CompareBranch 2 3 36 4 .r8 (.reg .r9) 3 91
  | leftCount : CompareBranch 6 7 36 8 .r8 (.reg .r10) 3 79
  | rightOffset : CompareBranch 11 12 36 13 .r8 (.reg .r9) 3 63
  | rightCount : CompareBranch 14 15 36 16 .r8 (.reg .r10) 3 55

theorem compareBranch {a b target next : Site} {reg : GPR} {right : Operand}
    {width : Nat} {disp base : Val} {s : Cpu}
    (pair : CompareBranch a b target next reg right width disp)
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base a)
    (canJump : canonical (sitePC base target) = true) :
    let t := step instructions[b.val]! (step instructions[a.val]! s)
    let taken := decide ((s.regs.get reg).toNat < (operandValue s right).toNat)
    Run base [a, b] s t ∧ t.rip = sitePC base (if taken then target else next) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  have compare : Compare a reg right width := by
    cases pair
    · exact .leftOffset
    · exact .leftCount
    · exact .rightOffset
    · exact .rightCount
  have branch : Branch b target next .b disp := by
    cases pair
    · exact .leftOffset
    · exact .leftCount
    · exact .rightOffset
    · exact .rightCount
  let tested := step instructions[a.val]! s
  obtain ⟨testPC, testRegs, testMem, testLive, carry, _⟩ := compareEffect compare s live
  have testedPC : tested.rip = sitePC base b := by
    rw [testPC, pc]
    apply fallThrough
    cases pair <;> rfl
  obtain ⟨jumpRun, jumpPC, jumpRegs, jumpMem, jumpLive⟩ :=
    branchStep branch (s := tested) (testMem ▸ image) testLive testedPC canJump
  change tested.flags.cf = decide ((s.regs.get reg).toNat < (operandValue s right).toNat) at carry
  have condition : Cc.eval .b tested.flags =
      decide ((s.regs.get reg).toNat < (operandValue s right).toNat) := carry
  rw [condition] at jumpPC
  exact ⟨(single a image live pc).trans jumpRun, jumpPC, jumpRegs.trans testRegs,
    jumpMem.trans testMem, jumpLive⟩

theorem operand_reg (s : Cpu) (reg : GPR) :
    operandValue s (.reg reg) = s.regs.get reg := by
  simp only [operandValue, Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask]
  exact BitVec.and_allOnes

end Libp2p.ByteEquality.X86_64
