import Proofs.CopyX86_64Loop

namespace Libp2p.Copy.X86_64

open X86

inductive Exit : Site → Site → Val → Prop where
  | success : Exit 48 49 0
  | tooSmall : Exit 50 51 1
  | invalid : Exit 52 53 2

set_option linter.unusedSimpArgs false in
theorem exitStatus {i j : Site} {code : Val} (why : Exit i j code) (s : Cpu) (live : s.ms = none) :
    let t := step instructions[i.val]! s
    let size := if code = 0 then (2 : Val) else 5
    t.rip = s.rip + size ∧ t.regs = { s.regs with rax := code } ∧ t.mem = s.mem ∧ t.ms = none := by
  cases why <;> first
    | rw [show instructions[(48 : Site).val]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ from rfl]
    | rw [show instructions[(50 : Site).val]! = ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ from rfl]
    | rw [show instructions[(52 : Site).val]! = ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ from rfl]
  all_goals
    simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView]

theorem finish {i j : Site} {code base : Val} {s : Cpu}
    (why : Exit i j code) (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base i) (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ t, Run base [i, j] s t ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      t.regs = { s.regs with rax := code, rsp := s.regs.rsp + 8 } ∧ t.mem = s.mem ∧ t.ms = none := by
  let a := step instructions[i.val]! s
  have effect := exitStatus why s live
  have aPC : a.rip = sitePC base j := by
    rw [show a.rip = _ from effect.1, entry]
    cases why <;> simp only [sitePC, BitVec.add_assoc] <;> rfl
  have aMem : a.mem = s.mem := effect.2.2.1
  have aRegs : a.regs = { s.regs with rax := code } := effect.2.1
  have aLive : a.ms = none := effect.2.2.2
  have jump : canonical (a.mem.readSize .q a.regs.rsp) = true := by
    rw [aMem, aRegs]
    exact target
  have instruction : instructions[j.val]! = ⟨.ret, 1⟩ := by cases why <;> rfl
  have final := Libp2p.VarintLength.X86_64.return_effect a aLive jump
  have first := fetchStep i image live entry
  have second := fetchStep j (aMem ▸ image) aLive aPC
  refine ⟨_, first.trans second, ?_, ?_, ?_, ?_⟩
  · rw [instruction, final.1, aMem, aRegs]
  · rw [instruction, final.2.2.1, aRegs]
  · rw [instruction, final.2.1, aMem]
  · rw [instruction, final.2.2.2]

/-- Fetched x86 transitions with an explicit stop test before each step. -/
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

end Libp2p.Copy.X86_64
