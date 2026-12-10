import Proofs.VarintLengthRISCV64Concurrency

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Libp2p.VarintLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- The three entry instructions read the input and initialize the loop. -/
theorem enter_local {p : Placement} {s : Machine} {base address outAddr : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 0)) (addressReg : s.regs.get? .x10 = some address)
    (aligned : address.toNat % 8 = 0) (loan : ∃ r ∈ inputs, Span r address 8) :
    ∃ t trace, ClosedReplay base (PeerSafe p base address outAddr) s trace t ∧ trace = entryTrace base address ∧ trace.length = 3 ∧ Frame p output s t ∧
      t.regs.get? .x5 = some (mappedBytes (p.view s) address 8) ∧
      t.regs.get? .x6 = some 1#64 ∧ t.regs.get? .x7 = some 128#64 ∧
      t.regs.get? .PC = some (sitePC base 3) ∧ t.mem = s.mem := by
  let s1 := writeAdvanced base 0 s .x5 (mappedBytes (p.view s) address 8)
  have pointer : (prepared base 0 s).regs.get? .x10 = some address := by
    simpa [prepared, put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert] using addressReg
  obtain ⟨h0, f0⟩ := (Frame.refl p output s).load boundary valid loaded even pc aligned loan pointer
  have pc1 : s1.regs.get? .PC = some (sitePC base 1) := by
    simp [s1, writeAdvanced, prepared, put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width]
  obtain ⟨h1, f1⟩ := f0.initialize boundary valid loaded even pc1
  let s2 := writeAdvanced base 1 s1 .x6 1#64
  have pc2 : s2.regs.get? .PC = some (sitePC base 2) := by
    simp [s2, s1, writeAdvanced, prepared, put, Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc]
  obtain ⟨h2, f2⟩ := f1.threshold boundary valid loaded even pc2
  have l0 := load_closed (out := outAddr) boundary valid loaded even aligned loan pointer pc
  have l1 := initialize_closed (input := address) (out := outAddr) (boundary.rebase f0.stable) valid (f0.image_preserved boundary loaded) even pc1
  have l2 := threshold_closed (input := address) (out := outAddr) (boundary.rebase f1.stable) valid (f1.image_preserved boundary loaded) even pc2
  let s3 := writeAdvanced base 2 s2 .x7 128#64
  refine ⟨s3, _, (l0.trans l1).trans l2, ?_, by simp, f2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [entryTrace, event, observe, addressReg, s1, s2, writeAdvanced, prepared, put,
      Discv5.RISCV64.LinuxRAM.put, Std.ExtDHashMap.get?_insert, sitePC, siteAt, sites]
  all_goals simp [s3, s2, s1, writeAdvanced, prepared, put, Discv5.RISCV64.LinuxRAM.put, Placement.view,
    Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel


end Libp2p.VarintLength.RISCV64
