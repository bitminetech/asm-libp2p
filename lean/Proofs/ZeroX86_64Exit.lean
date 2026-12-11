import Proofs.ZeroX86_64Dispatch

namespace Libp2p.Zero.X86_64

open X86

inductive BeforeReturn (base stop : Val) : Nat → Cpu → Cpu → Prop where
  | done (s : Cpu) : BeforeReturn base stop 0 s s
  | next {site s t final n} : s.rip ≠ stop → StepAt base site s t →
      BeforeReturn base stop n t final → BeforeReturn base stop (n + 1) s final

theorem firstReturn {base stop : Val} {s t : Cpu} {sites : List Site}
    (run : Run base sites s t) (outside : ∀ site : Site, stop ≠ sitePC base site) :
    BeforeReturn base stop sites.length s t := by
  induction run with
  | refl => exact .done _
  | next one _ ih =>
    cases one with
    | exec pc live fetched =>
      exact .next (by rw [pc]; exact Ne.symm (outside _)) (.exec pc live fetched) ih

set_option linter.unusedSimpArgs false in
theorem rejectCode (s : Cpu) (live : s.ms = none) :
    let t := step instructions[25]! s
    t.rip = s.rip + 5#64 ∧ t.regs = { s.regs with rax := 1#64 } ∧
      t.mem = s.mem ∧ t.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
    Value.trunc, Size.mask, Value.writeView]

theorem returnFetched {base : Val} {s : Cpu} (good : Bool)
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base (if good then 24 else 26))
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let site : Site := if good then 24 else 26
    ∃ t, Run base [site] s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.regs = { s.regs with rsp := s.regs.rsp + 8#64 } ∧ t.mem = s.mem ∧ t.ms = none := by
  let site : Site := if good then 24 else 26
  have op : instructions[site.val]! = ⟨.ret, 1⟩ := by cases good <;> rfl
  have effect := Libp2p.VarintLength.X86_64.return_effect s live target
  refine ⟨_, single site image live entry, ?_⟩
  change (step instructions[site.val]! s).rip = _ ∧ _
  rw [op]
  exact ⟨effect.1, effect.2.2.1, effect.2.1, effect.2.2.2⟩

theorem rejected {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base 25)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, Run base [25, 26] s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.regs = { s.regs with rax := 1#64, rsp := s.regs.rsp + 8#64 } ∧
      t.mem = s.mem ∧ t.ms = none := by
  let a := step instructions[25]! s
  obtain ⟨rip, regs, mem, running⟩ := rejectCode s live
  have atReturn : a.rip = sitePC base 26 := by
    rw [show a.rip = _ from rip, entry]
    exact fallThrough base 5 rfl
  have word : canonical (a.mem.readSize .q a.regs.rsp) = true := by
    rw [show a.mem = _ from mem, show a.regs = _ from regs]
    exact target
  obtain ⟨t, ret, returned, finalRegs, finalMem, finalLive⟩ :=
    returnFetched false (mem ▸ image) running atReturn word
  refine ⟨t, (single 25 image live entry).trans ret, ?_, ?_, finalMem.trans mem, finalLive⟩
  · rw [returned, show a.mem = _ from mem, show a.regs = _ from regs]
  · rw [finalRegs, show a.regs = _ from regs]

end Libp2p.Zero.X86_64
