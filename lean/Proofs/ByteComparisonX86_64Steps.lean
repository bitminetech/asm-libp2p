import Models.ByteComparisonX86_64
import Proofs.ByteEqualityX86_64Equal
import Proofs.MplexHeaderX86_64

namespace Libp2p.ByteComparison.X86_64

open X86

open VarintPut.X86_64 (Observation)

def observe (s : Cpu) (i : Instr) : Observation :=
  match i.op with
  | .bin .sub width (.reg _) (.mem ea) =>
    ⟨s.rip, i.len, some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), width.bytes), none⟩
  | .call _ => ⟨s.rip, i.len, none, some (s.regs.rsp - 8#64, 8)⟩
  | _ => ByteEquality.X86_64.observe s i

def StepAt (base : Val) (i : Site) (s t : Cpu) : Prop :=
  s.rip = sitePC base i ∧ s.ms = none ∧ fetch base s = some instructions[i.val]! ∧
    t = step instructions[i.val]! s

inductive Run (base : Val) : List Site → Cpu → Cpu → Prop where
  | refl (s : Cpu) : Run base [] s s
  | next {i sites s t u} : StepAt base i s t → Run base sites t u → Run base (i :: sites) s u

theorem Run.trans {base : Val} {xs ys : List Site} {s t u : Cpu}
    (first : Run base xs s t) (last : Run base ys t u) : Run base (xs ++ ys) s u := by
  induction first with
  | refl => exact last
  | next one _ ih => exact .next one (ih last)

theorem single {base : Val} {s : Cpu} (i : Site) (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base i) :
    Run base [i] s (step instructions[i.val]! s) :=
  .next ⟨pc, live, fetch_site base s i image pc, rfl⟩ (.refl _)

inductive DescriptorLoad : Site → GPR → Val → Nat → Prop where
  | leftLength : DescriptorLoad 1 .r8 32 4
  | rightLength : DescriptorLoad 2 .r9 40 4
  | leftExtent : DescriptorLoad 5 .r10 0 3
  | rightExtent : DescriptorLoad 10 .r10 16 4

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
  | lengths : Compare 3 .r9 (.reg .r8) 3
  | leftCount : Compare 8 .r10 (.reg .r8) 3
  | rightCount : Compare 13 .r10 (.reg .r9) 3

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

inductive Branch : Site → Site → Site → Cc → Val → Prop where
  | lengths : Branch 4 20 5 .e 43
  | leftOffset : Branch 7 18 8 .b 27
  | leftCount : Branch 9 18 10 .b 22
  | rightOffset : Branch 12 18 13 .b 12
  | rightCount : Branch 14 18 15 .b 7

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


inductive Subtract : Site → Val → Prop where
  | left : Subtract 6 8
  | right : Subtract 11 24

set_option linter.unusedSimpArgs false in
theorem subtractEffect {i : Site} {off : Val} (op : Subtract i off) (s : Cpu)
    (live : s.ms = none) :
    let t := step instructions[i.val]! s
    let lhs := s.regs.r10
    let rhs := s.mem.readSize .q (s.regs.rdi + off)
    t.rip = s.rip + 4#64 ∧ t.regs = {s.regs with r10 := lhs - rhs} ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.flags.cf = decide (lhs.toNat < rhs.toNat) := by
  have opcode : instructions[i.val]! = ⟨.bin .sub .q (.reg .r10) (.mem {base := some .rdi, disp := off}), 4⟩ :=
    by cases op <;> rfl
  rw [opcode]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Flags.sub, Flags.subCF,
    Flags.subResult, Value.uval, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full]

set_option linter.unusedSimpArgs false in
theorem enterFrame (s : Cpu) (live : s.ms = none) :
    let t := step instructions[0]! s
    t.rip = s.rip + 4#64 ∧ t.regs = {s.regs with rsp := s.regs.rsp - 8#64} ∧ t.mem = s.mem ∧ t.ms = none := by
  rw [show instructions[0]! = ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Flags.subResult,
    Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView, and_full]

theorem leaveFrame (s : Cpu) (live : s.ms = none) :
    let t := step instructions[21]! s
    t.rip = s.rip + 4#64 ∧ t.regs = {s.regs with rsp := s.regs.rsp + 8#64} ∧ t.mem = s.mem ∧ t.ms = none := by
  obtain ⟨regs, mem, rip, status⟩ := MplexHeader.X86_64.add_effect s live .rsp 8
  exact ⟨rip, regs, mem, status⟩

end Libp2p.ByteComparison.X86_64
