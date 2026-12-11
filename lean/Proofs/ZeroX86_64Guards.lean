import Proofs.ZeroX86_64Entry

namespace Libp2p.Zero.X86_64

open X86

inductive CompareBranch : Site → Site → Site → Site → GPR → Operand → Nat → Val → Prop where
  | offset : CompareBranch 2 3 25 4 .rcx (.reg .rdx) 3 57
  | count : CompareBranch 6 7 25 8 .rcx (.reg .r8) 3 45
  | word : CompareBranch 12 13 18 14 .r8 (.imm 8) 4 13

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
    · exact .offset
    · exact .count
    · exact .word
  have branch : Branch b target next .b disp := by
    cases pair
    · exact .offset
    · exact .count
    · exact .word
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

theorem byteBranch {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 18)
    (canJump : canonical (sitePC base 24) = true) :
    let t := step instructions[19]! (step instructions[18]! s)
    Run base [18, 19] s t ∧
      t.rip = sitePC base (if s.regs.r8 = 0#64 then 24 else 20) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  let tested := step instructions[18]! s
  obtain ⟨atPC, regs, mem, running, zero⟩ := testEffect .byteCount s live
  have testPC : tested.rip = sitePC base 19 := by
    change tested.rip = s.rip + 3#64 at atPC
    rw [atPC, pc]
    exact fallThrough base 3 rfl
  obtain ⟨jump, rip, sameRegs, sameMem, alive⟩ :=
    branchStep .byte (s := tested) (mem ▸ image) running testPC canJump
  change tested.flags.zf = (s.regs.r8 == 0#64) at zero
  have effect : Cc.eval .e tested.flags = decide (s.regs.r8 = 0#64) := by
    rw [show Cc.eval .e tested.flags = tested.flags.zf by rfl, zero]
    exact Bool.eq_iff_iff.mpr (by simp)
  simp only [effect, decide_eq_true_eq] at rip
  exact ⟨(single 18 image live pc).trans jump, rip, sameRegs.trans regs, sameMem.trans mem, alive⟩

end Libp2p.Zero.X86_64
