import Proofs.MsIsX86_64Setup
import Proofs.VarintLengthX86_64

namespace Libp2p.MsIs.X86_64

open X86

set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

theorem finishRun {base : Val} {s u : Cpu} (e : Entry base s)
    (loaded : HasImage base u.mem) (stack : u.regs.rsp = job s) (pc : u.rip = resume base)
    (savedReturn : u.mem.readSize .q s.regs.rsp = returnAddress s)
    (live : u.ms = none) :
    ∃ t, LocalRun base ([18, 19, 20].map (wrapperObserve base s)) u t ∧
      t.rip = returnAddress s ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 := by
  generalize h18 : step instructions[18]! u = a
  have e18 : a.regs = {u.regs with rax := 0} ∧ a.rip = base + 89 ∧
      a.mem = u.mem ∧ a.ms = none := by
    rw [← h18]
    simpa [pc, resume, BitVec.add_assoc] using VarintLength.X86_64.zero_effect u live
  generalize h19 : step instructions[19]! a = b
  have recover : job s + 56#64 = s.regs.rsp := by unfold job; exact BitVec.sub_add_cancel _ _
  have e19 : b.regs = {a.regs with rsp := s.regs.rsp} ∧ b.mem = a.mem ∧
      b.rip = base + 93 ∧ b.ms = none := by
    rw [← h19]
    have effect := MplexHeader.X86_64.add_effect a e18.2.2.2 .rsp 56
    simpa [e18.1, e18.2.1, stack, Regs.get, Regs.set, recover, BitVec.add_assoc] using effect
  have returnWord : b.mem.readSize .q b.regs.rsp = returnAddress s := by
    simp only [e19.2.1, e18.2.2.1, e19.1, savedReturn]
  have canonicalTarget : canonical (b.mem.readSize .q b.regs.rsp) = true := by
    rw [returnWord]
    exact e.returnCanonical
  generalize h20 : step instructions[20]! b = t
  have e20 : t.rip = returnAddress s ∧ t.mem = b.mem ∧
      t.regs = {b.regs with rsp := b.regs.rsp + 8} ∧ t.ms = none := by
    rw [← h20]
    simpa only [returnWord] using VarintLength.X86_64.return_effect b e19.2.2.2 canonicalTarget
  have l18 := atSite (o := wrapperObserve base s 18) 18 loaded live
    (show u.rip = site base 18 by simp [pc, resume, site, offsets]) h18
    (by simp [show instructions[(↑(18 : Fin 21) : Nat)]! = (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ : Instr) from rfl,
        show instructions[18]! = (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ : Instr) from rfl,
      observe, VarintPut.X86_64.observe, wrapperObserve, pc, resume, site, offsets,
      instructions, sites] <;> rfl)
  have l19 := atSite (o := wrapperObserve base s 19) 19 (e18.2.2.1.symm ▸ loaded) e18.2.2.2
    (show a.rip = site base 19 by simp [e18.2.1, site, offsets]) h19
    (by simp [show instructions[(↑(19 : Fin 21) : Nat)]! = (⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ : Instr) from rfl,
        show instructions[19]! = (⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ : Instr) from rfl,
      observe, VarintPut.X86_64.observe, wrapperObserve, e18.2.1, site, offsets,
      instructions, sites] <;> rfl)
  have l20 := atSite (o := wrapperObserve base s 20) 20
    ((e19.2.1.trans e18.2.2.1).symm ▸ loaded) e19.2.2.2
    (show b.rip = site base 20 by simp [e19.2.2.1, site, offsets]) h20
    (by simp [show instructions[(↑(20 : Fin 21) : Nat)]! = (⟨.ret, 1⟩ : Instr) from rfl,
        show instructions[20]! = (⟨.ret, 1⟩ : Instr) from rfl,
      observe, VarintPut.X86_64.observe, wrapperObserve, e19.2.2.1, e19.1, site, offsets,
      instructions, sites] <;> rfl)
  refine ⟨t, .next l18 (.next l19 (.next l20 (.done t))), e20.1,
    e20.2.1.trans (e19.2.1.trans e18.2.2.1), e20.2.2.2, ?_, ?_⟩
  · simp only [e20.2.2.1, e19.1]
  · simp only [e20.2.2.1, e19.1, e18.1]

end Libp2p.MsIs.X86_64
