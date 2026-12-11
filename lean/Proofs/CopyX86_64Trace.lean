import Proofs.CopyX86_64Steps

namespace Libp2p.Copy.X86_64

open X86

theorem Run.trans {base : Val} {a b c : Cpu} {front back : List Site}
    (ab : Run base front a b) (bc : Run base back b c) :
    Run base (front ++ back) a c := by
  induction ab with
  | refl => exact bc
  | next one _ ih => exact .next one (ih bc)

theorem fetchStep {base : Val} {s : Cpu} (site : Site)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (entry : s.rip = sitePC base site) :
    Run base [site] s (step instructions[site.val]! s) :=
  .next (.exec entry live (fetch_site base s site.val site.isLt loaded entry)) (.refl _)

private theorem and_full (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
theorem wordCompare (s : Cpu) (running : s.ms = none) :
    let t := step instructions[32]! s
    t.rip = s.rip + 4 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.cf = decide (s.regs.r10.toNat < 8) := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.sub, Flags.subCF,
    Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
theorem byteCompare (s : Cpu) (running : s.ms = none) :
    let t := step instructions[40]! s
    t.rip = s.rip + 3 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.zf = (s.regs.r10 == 0) := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult,
    Value.isZero, Value.trunc, Size.mask, and_full]

set_option maxHeartbeats 900000 in
theorem wordLoopHead {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = sitePC base 32)
    (jump : canonical (sitePC base 40) = true) :
    let a := step instructions[32]! s
    let t := step instructions[33]! a
    Run base [32, 33] s t ∧
      t.rip = sitePC base (if s.regs.r10.toNat < 8 then 40 else 34) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  let a := step instructions[32]! s
  have compare := wordCompare s running
  have aPC : a.rip = sitePC base 33 := by
    rw [show a.rip = _ from compare.1, entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have first := fetchStep 32 loaded running entry
  have second := fetchStep 33 (s := a) (compare.2.2.1 ▸ loaded) compare.2.2.2.1 aPC
  refine ⟨first.trans second, ?_⟩
  have target : a.rip + 2#64 + 20#64 = sitePC base 40 := by
    rw [aPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have next : a.rip + 2#64 = sitePC base 34 := by
    rw [aPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  change (step ⟨.jcc .b 20, 2⟩ a).rip = _ ∧
    (step ⟨.jcc .b 20, 2⟩ a).regs = s.regs ∧
    (step ⟨.jcc .b 20, 2⟩ a).mem = s.mem ∧ (step ⟨.jcc .b 20, 2⟩ a).ms = none
  have live : a.ms = none := compare.2.2.2.1
  have carry : a.flags.cf = decide (s.regs.r10.toNat < 8) := compare.2.2.2.2
  have noLock : (Op.jcc .b 20).lockIllegal = false := rfl
  by_cases small : s.regs.r10.toNat < 8
  · have effect : step ⟨.jcc .b 20, 2⟩ a = a.setRip (sitePC base 40) := by
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, Cc.eval, carry, small, decide_true, if_true]
      change a.setRipChecked (a.rip + 2#64 + 20#64) = _
      rw [target]
      simp [Cpu.setRipChecked, Cpu.setRip, jump]
    rw [effect, if_pos small]
    exact ⟨rfl, compare.2.1, compare.2.2.1, live⟩
  · have effect : step ⟨.jcc .b 20, 2⟩ a = a.setRip (sitePC base 34) := by
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, Cc.eval, carry, small, decide_false, next]
    rw [effect, if_neg small]
    exact ⟨rfl, compare.2.1, compare.2.2.1, live⟩

set_option maxHeartbeats 900000 in
theorem byteLoopHead {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = sitePC base 40)
    (jump : canonical (sitePC base 48) = true) :
    let a := step instructions[40]! s
    let t := step instructions[41]! a
    Run base [40, 41] s t ∧
      t.rip = sitePC base (if s.regs.r10 = 0#64 then 48 else 42) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  let a := step instructions[40]! s
  have compare := byteCompare s running
  have aPC : a.rip = sitePC base 41 := by
    rw [show a.rip = _ from compare.1, entry]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have first := fetchStep 40 loaded running entry
  have second := fetchStep 41 (s := a) (compare.2.2.1 ▸ loaded) compare.2.2.2.1 aPC
  refine ⟨first.trans second, ?_⟩
  have target : a.rip + 2#64 + 15#64 = sitePC base 48 := by
    rw [aPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  have next : a.rip + 2#64 = sitePC base 42 := by
    rw [aPC]
    simp only [sitePC, BitVec.add_assoc]
    rfl
  change (step ⟨.jcc .e 15, 2⟩ a).rip = _ ∧
    (step ⟨.jcc .e 15, 2⟩ a).regs = s.regs ∧
    (step ⟨.jcc .e 15, 2⟩ a).mem = s.mem ∧ (step ⟨.jcc .e 15, 2⟩ a).ms = none
  have live : a.ms = none := compare.2.2.2.1
  have zeroFlag : a.flags.zf = (s.regs.r10 == 0) := compare.2.2.2.2
  have noLock : (Op.jcc .e 15).lockIllegal = false := rfl
  by_cases empty : s.regs.r10 = 0#64
  · have effect : step ⟨.jcc .e 15, 2⟩ a = a.setRip (sitePC base 48) := by
      have flag : a.flags.zf = true := by simp [zeroFlag, empty]
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, Cc.eval, flag, if_true]
      change a.setRipChecked (a.rip + 2#64 + 15#64) = _
      rw [target]
      simp [Cpu.setRipChecked, Cpu.setRip, jump]
    rw [effect, if_pos empty]
    exact ⟨rfl, compare.2.1, compare.2.2.1, live⟩
  · have effect : step ⟨.jcc .e 15, 2⟩ a = a.setRip (sitePC base 42) := by
      have flag : a.flags.zf = false := by simp [zeroFlag, empty]
      simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, Cc.eval, flag, Bool.false_eq_true, if_false, next]
    rw [effect, if_neg empty]
    exact ⟨rfl, compare.2.1, compare.2.2.1, live⟩

end Libp2p.Copy.X86_64
