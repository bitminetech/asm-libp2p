import Proofs.VarintPutRISCV64Concurrency

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Libp2p.VarintPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem ClosedReplay.trans {base : Address} {safe : Address → Prop} {s t u : Machine}
    {xs ys : List Site} (left : ClosedReplay base safe s xs t)
    (right : ClosedReplay base safe t ys u) : ClosedReplay base safe s (xs ++ ys) u := by
  induction left with
  | done _ => exact right
  | next step rest ih => exact .next step (ih right)

theorem Frame.setup_prefix_closed {p : Placement} {s : Machine} {base input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (readable : ∃ r ∈ inputs, Span r input 8) (inAligned : input.toNat % 8 = 0)
    (first : Span output (out + 8#64) 8) (firstAligned : (out + 8#64).toNat % 8 = 0)
    (second : Span output (out + 16#64) 8) (secondAligned : (out + 16#64).toNat % 8 = 0) :
    let value := mappedBytes (p.view (Libp2p.VarintPut.RISCV64.prepared base 0 s)) input 8
    let one := writeAdvanced base 0 s .x12 value
    let two := clearState base 1 one (p.physical (out + 8#64))
    let three := clearState base 2 two (p.physical (out + 16#64))
    ClosedReplay base (PeerSafe p base input out) s [siteAt 0, siteAt 1, siteAt 2] three ∧ Frame p output s three := by
  dsimp only
  let value := mappedBytes (p.view (Libp2p.VarintPut.RISCV64.prepared base 0 s)) input 8
  let one := writeAdvanced base 0 s .x12 value
  let two := clearState base 1 one (p.physical (out + 8#64))
  let three := clearState base 2 two (p.physical (out + 16#64))
  have initial := Frame.refl p output s
  have inPrepared : (Libp2p.VarintPut.RISCV64.prepared base 0 s).regs.get? .x10 = some input := by
    rw [prepared_read_other _ _ _ _ (by decide)]
    exact inPtr
  obtain ⟨r0, f0⟩ := initial.load_input boundary valid loaded even pc inPrepared readable inAligned
  have pc1 : one.regs.get? .PC = some (sitePC base 1) := by
    have h := writeAdvanced_pc base 0 s .x12 value
    simpa [one, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have out1 : (Libp2p.VarintPut.RISCV64.prepared base 1 one).regs.get? .x11 = some out := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact outPtr
  obtain ⟨r1, f1⟩ := f0.clear_first boundary valid loaded even pc1 out1 first firstAligned
  have pc2 : two.regs.get? .PC = some (sitePC base 2) := by
    have h := clearState_pc base 1 one (p.physical (out + 8#64))
    simpa [two, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have out2 : (Libp2p.VarintPut.RISCV64.prepared base 2 two).regs.get? .x11 = some out := by
    rw [prepared_read_other _ _ _ _ (by decide), clearState_read_other _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact outPtr
  obtain ⟨r2, f2⟩ := f1.clear_second boundary valid loaded even pc2 out2 second secondAligned
  have c0 := load_closed (out := out) boundary valid loaded even pc inPrepared readable inAligned
  have c1 := clear_first_closed (input := input) (boundary.rebase f0.stable) valid
    (f0.image_preserved boundary loaded) even pc1 out1 first firstAligned
  have c2 := clear_second_closed (input := input) (boundary.rebase f1.stable) valid
    (f1.image_preserved boundary loaded) even pc2 out2 second secondAligned
  exact ⟨c0.trans (c1.trans c2), f2⟩


end Libp2p.VarintPut.RISCV64
