import Proofs.CopyX86_64Entry

namespace Libp2p.Copy.X86_64

open X86

def comparison (cc : Cc) (lhs rhs : Val) : Bool :=
  Cc.eval cc { (default : Flags) with cf := decide (lhs.toNat < rhs.toNat), zf := lhs == rhs }

inductive CompareBranch : Site → Site → Site → Site → GPR → Operand → Nat → Cc → Val → Prop where
  | destinationOffset : CompareBranch 3 4 50 5 .rax (.reg .r11) 3 .b 126
  | destinationCount : CompareBranch 6 7 50 8 .rax (.reg .r10) 3 .b 118
  | mode : CompareBranch 13 14 52 15 .rcx (.imm 1) 4 .ne 102
  | order : CompareBranch 17 18 23 19 .r11 (.reg .r9) 3 .be 11
  | overlap : CompareBranch 21 22 52 23 .r8 (.reg .r10) 3 .b 81
  | sourceOffset : CompareBranch 25 26 50 27 .rax (.reg .r9) 3 .b 63
  | sourceCount : CompareBranch 28 29 50 30 .rax (.reg .r10) 3 .b 55

theorem compareBranch {a b target next : Site} {reg : GPR} {right : Operand}
    {width : Nat} {cc : Cc} {disp base : Val} {s : Cpu}
    (pair : CompareBranch a b target next reg right width cc disp)
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base a)
    (canJump : canonical (sitePC base target) = true) :
    let t := step instructions[b.val]! (step instructions[a.val]! s)
    let taken := comparison cc (s.regs.get reg) (operandValue s right)
    Run base [a, b] s t ∧ t.rip = sitePC base (if taken then target else next) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  have compare : Compare a reg right width := by
    cases pair
    · exact .destinationOffset
    · exact .destinationCount
    · exact .mode
    · exact .offsets
    · exact .gap
    · exact .sourceOffset
    · exact .sourceCount
  have branch : Branch b target next cc disp := by
    cases pair
    · exact .destinationOffset
    · exact .destinationCount
    · exact .badMode
    · exact .ordered
    · exact .overlap
    · exact .sourceOffset
    · exact .sourceCount
  let tested := step instructions[a.val]! s
  obtain ⟨testPC, testRegs, testMem, testLive, carry, zero⟩ := compareEffect compare s live
  have testedPC : tested.rip = sitePC base b := by
    rw [testPC, pc]
    apply fallThrough
    cases pair <;> rfl
  obtain ⟨jumpRun, jumpPC, jumpRegs, jumpMem, jumpLive⟩ :=
    branchStep branch (s := tested) (testMem ▸ image) testLive testedPC canJump
  change tested.flags.cf = decide ((s.regs.get reg).toNat < (operandValue s right).toNat) at carry
  change tested.flags.zf = (s.regs.get reg == operandValue s right) at zero
  have condition : Cc.eval cc tested.flags = comparison cc (s.regs.get reg) (operandValue s right) := by
    cases pair <;> simp only [comparison, Cc.eval, carry, zero]
  rw [condition] at jumpPC
  exact ⟨(fetchStep a image live pc).trans jumpRun, jumpPC, jumpRegs.trans testRegs,
    jumpMem.trans testMem, jumpLive⟩

inductive TestBranch : Site → Site → Site → Site → GPR → Cc → Val → Prop where
  | mode : TestBranch 11 12 25 13 .rcx .e 34
  | extent : TestBranch 15 16 52 17 .rax .ne 97

theorem testBranch {a b target next : Site} {reg : GPR}
    {cc : Cc} {disp base : Val} {s : Cpu} (pair : TestBranch a b target next reg cc disp)
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base a)
    (canJump : canonical (sitePC base target) = true) :
    let t := step instructions[b.val]! (step instructions[a.val]! s)
    let taken := Cc.eval cc { (default : Flags) with zf := s.regs.get reg == 0 }
    Run base [a, b] s t ∧ t.rip = sitePC base (if taken then target else next) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  have test : RegisterTest a reg := by
    cases pair
    · exact .mode
    · exact .extent
  have branch : Branch b target next cc disp := by
    cases pair
    · exact .separate
    · exact .nonempty
  let tested := step instructions[a.val]! s
  obtain ⟨testPC, testRegs, testMem, testLive, zero⟩ := testEffect test s live
  have testedPC : tested.rip = sitePC base b := by
    rw [testPC, pc]
    exact fallThrough base 3 (by cases pair <;> rfl)
  obtain ⟨jumpRun, jumpPC, jumpRegs, jumpMem, jumpLive⟩ :=
    branchStep branch (s := tested) (testMem ▸ image) testLive testedPC canJump
  change tested.flags.zf = (s.regs.get reg == 0) at zero
  have condition : Cc.eval cc tested.flags = Cc.eval cc { (default : Flags) with zf := s.regs.get reg == 0 } := by
    cases pair <;> simp only [Cc.eval, zero]
  rw [condition] at jumpPC
  exact ⟨(fetchStep a image live pc).trans jumpRun, jumpPC, jumpRegs.trans testRegs,
    jumpMem.trans testMem, jumpLive⟩

end Libp2p.Copy.X86_64
