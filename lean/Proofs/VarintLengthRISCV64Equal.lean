import Requirements.VarintLengthRISCV64Equal
import Proofs.VarintLengthRISCV64Schedule

namespace Libp2p.VarintLength.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

private theorem witness (p : Placement) (s : Machine) (base input out target : Address)
    (inputs : List Region) (output : Region) (entry : Entry p s base input out target inputs output) :
    ∃ u, Run p s u base input out target ∧ outputBytes p s u input out ∧
      Frame p output s u ∧ u.regs.get? .x10 = some 0#64 ∧ u.regs.get? .PC = some target ∧
      (trace p s base input out).length ≤ 43 := by
  obtain ⟨u, events, run, eq, bound, frame, status, ret, bytes⟩ :=
    invoke_output entry.boundary entry.codeValid entry.loaded entry.codeAligned entry.pc entry.inputReg
      entry.outputReg entry.linkReg entry.inputAligned entry.outputAligned entry.linkAligned
      entry.inputLoan entry.outputLoan entry.returnOutside
  refine ⟨u, ?_, ?_, frame, status, ret, ?_⟩
  · simpa [Run, trace, eq] using run
  · simpa [outputBytes, value] using bytes
  · simpa [trace, eq] using bound

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, bytes, rest⟩ := witness p s base input out target inputs output entry
    exact ⟨u, run, bytes⟩
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, bytes, frame, status, ret, bound⟩ := witness p s base input out target inputs output entry
    exact ⟨u, run, ret, status, frame.stable.1.registers⟩
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, bytes, frame, rest⟩ := witness p s base input out target inputs output entry
    exact ⟨u, run, frame, bytes⟩
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, bytes, frame, status, ret, bound⟩ := witness p s base input out target inputs output entry
    exact ⟨u, run, bound, ret⟩
  · intro p s base input out target inputs output entry slots size safe
    simpa [trace, outputBytes, value] using
      invoke_scheduled entry.boundary entry.codeValid entry.loaded entry.codeAligned entry.pc entry.inputReg
        entry.outputReg entry.linkReg entry.inputAligned entry.outputAligned entry.linkAligned
        entry.inputLoan entry.outputLoan slots size safe
  · intro p q s t base input out target otherTarget inputs output otherInputs otherOutput first second same
    simp only [trace, same]
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, bytes, frame, rest⟩ := witness p s base input out target inputs output entry
    exact ⟨u, run, frame, bytes⟩
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro p s base input out target inputs output entry
    obtain ⟨u, run, bytes, frame, status, ret, bound⟩ := witness p s base input out target inputs output entry
    exact ⟨u, run, bound, ret⟩
  · intro p s base input out target inputs output entry
    obtain ⟨u, run, bytes, frame, rest⟩ := witness p s base input out target inputs output entry
    exact ⟨u, run, frame.stable.1.tags, frame.stable.1.effects, frame.stable.1.cycles, frame.stable.1.choices⟩

end Libp2p.VarintLength.RISCV64
