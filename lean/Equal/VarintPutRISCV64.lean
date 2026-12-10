import Requirements.VarintPutRISCV64

noncomputable section

namespace Libp2p.VarintPut.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

private theorem scheduledOutput {p : Placement} {s u : Machine} {input out : Address}
    (payload : ∀ i, (h : i < (bytes p s input).length) →
      (p.view u).byteAt (out + 8#64 + BitVec.ofNat 64 i) = (bytes p s input)[i])
    (size : ∀ i < 8, (p.view u).byteAt (out + BitVec.ofNat 64 i) =
      ((BitVec.ofNat 64 (bytes p s input).length) >>> (8 * i)).setWidth 8)
    (tail : ∀ i, (bytes p s input).length ≤ i → i < 16 →
      (p.view u).byteAt (out + 8#64 + BitVec.ofNat 64 i) = 0) :
    outputBytes p s u input out := by
  refine ⟨size, ?_⟩
  intro i hi
  by_cases inside : i < (bytes p s input).length
  · simpa [List.getElem?_eq_getElem inside] using payload i inside
  · simpa [List.getElem?_eq_none (Nat.le_of_not_gt inside)] using tail i (Nat.le_of_not_gt inside) hi

private theorem spanAt {output : Region} {out : Address} (loan : Span output out 24)
    {offset width : Nat} (within : offset + width ≤ 24) : Span output (out + BitVec.ofNat 64 offset) width := by
  intro i hi
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using loan (offset + i) (by omega)

private theorem offsetAligned {out : Address} (aligned : out.toNat % 8 = 0)
    {offset : Nat} (multiple : offset % 8 = 0) :
    (out + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (show 8 ∣ 2 ^ 64 by decide),
    BitVec.toNat_ofNat, Nat.add_mod, Nat.mod_mod_of_dvd _ (show 8 ∣ 2 ^ 64 by decide),
    aligned, multiple]

private def callFacts (p : Placement) (s : Machine) (base input out target : Address)
    (inputs : List Region) (output : Region) (entry : Entry p s base input out target inputs output) :=
  actual_scheduled_fixed_output entry.boundary entry.codeValid entry.loaded entry.codeAligned entry.pc
    entry.inputReg entry.outputReg entry.linkReg entry.inputLoan entry.inputAligned
    (spanAt (offset := 8) entry.outputLoan (by decide)) (offsetAligned (offset := 8) entry.outputAligned (by decide))
    (spanAt (offset := 16) entry.outputLoan (by decide)) (offsetAligned (offset := 16) entry.outputAligned (by decide))
    (fun i hi => spanAt (offset := 8) (width := 10) entry.outputLoan (by decide) i (by omega))
    (fun i hi => entry.outputLoan i (by omega)) entry.outputAligned entry.linkAligned entry.returnOutside

private theorem witness (p : Placement) (s : Machine) (base input out target : Address)
    (inputs : List Region) (output : Region) (entry : Entry p s base input out target inputs output) :
    ∃ u, Run p s u base input out target ∧ outputBytes p s u input out ∧
      Frame p output s u ∧ u.regs.get? .x10 = some 0#64 ∧ u.regs.get? .PC = some target ∧
      (trace p s input).length ≤ 67 := by
  obtain ⟨u, bound, run, frame, schedules⟩ := callFacts p s base input out target inputs output entry
  let empty : List (List (Address × BitVec 8)) := List.replicate (trace p s input).length []
  have noWrites : empty.flatten = [] := by simp [empty]
  obtain ⟨_, ret, status, payload, size, tail⟩ :=
    schedules empty (by simp [empty, trace]) (by simp [noWrites])
  simp only [noWrites, applyPeerWrites] at ret status payload size tail
  exact ⟨u, run, scheduledOutput payload size tail, frame, status, ret, bound⟩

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
    obtain ⟨u, _, _, _, schedules⟩ := callFacts p s base input out target inputs output entry
    obtain ⟨run, ret, status, payload, length, tail⟩ := schedules slots size safe
    exact ⟨applyPeerWrites u slots.flatten, run, status, ret, scheduledOutput payload length tail⟩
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

end Libp2p.VarintPut.RISCV64
