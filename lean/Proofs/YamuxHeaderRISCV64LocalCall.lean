import Proofs.YamuxHeaderRISCV64Concurrency

set_option linter.unusedSimpArgs false

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Four independent input words are loaded before the first output byte. -/
theorem load_inputs_local {p : Placement} {s : Machine} {base : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (a b c d : Address)
    (pa : s.regs.get? .x10 = some a) (pb : s.regs.get? .x11 = some b)
    (pc' : s.regs.get? .x12 = some c) (pd : s.regs.get? .x13 = some d)
    (aa : a.toNat % 8 = 0) (ab : b.toNat % 8 = 0)
    (ac : c.toNat % 8 = 0) (ad : d.toNat % 8 = 0)
    (la : ∃ r ∈ inputs, Span r a 8) (lb : ∃ r ∈ inputs, Span r b 8)
    (lc : ∃ r ∈ inputs, Span r c 8) (ld : ∃ r ∈ inputs, Span r d 8) :
    ∃ t, LocalReplay base (PeerSafe p base inputs output) s [siteAt 0, siteAt 1, siteAt 2, siteAt 3] t ∧ Frame p output s t ∧
      t.regs.get? .x5 = some (mappedBytes (p.view s) a 8) ∧
      t.regs.get? .x6 = some (mappedBytes (p.view s) b 8) ∧
      t.regs.get? .x7 = some (mappedBytes (p.view s) c 8) ∧
      t.regs.get? .x28 = some (mappedBytes (p.view s) d 8) ∧
      t.regs.get? .PC = some (sitePC base 4) ∧ t.mem = s.mem := by
  let s1 := writeAdvanced base 0 s .x5 (mappedBytes (p.view s) a 8)
  have pointer0 : (prepared base 0 s).regs.get? .x10 = some a := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using pa
  obtain ⟨h0, f0⟩ := (Frame.refl p output s).load_0 boundary valid loaded even pc aa la pointer0
  have l0 : LocalReplay base (PeerSafe p base inputs output) _ [siteAt 0] _ :=
    .next h0 (by
      intro peer byte safe
      exact load_0_peer boundary safe.ordinary safe.code valid loaded even aa la pointer0 (safe.input a la) pc) (.done _)
  have pc1 : s1.regs.get? .PC = some (sitePC base 1) := by
    simp [s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width]
  have pointer1 : (prepared base 1 s1).regs.get? .x11 = some b := by
    simpa [s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pb
  obtain ⟨h1, f1⟩ := f0.load_1 boundary valid loaded even pc1 ab lb pointer1
  have l1 : LocalReplay base (PeerSafe p base inputs output) _ [siteAt 1] _ :=
    .next h1 (by
      intro peer byte safe
      exact load_1_peer (boundary.rebase f0.stable) safe.ordinary safe.code valid (f0.image_preserved boundary loaded) even ab lb pointer1 (safe.input b lb) pc1) (.done _)
  let s2 := writeAdvanced base 1 s1 .x6 (mappedBytes (p.view s1) b 8)
  have pc2 : s2.regs.get? .PC = some (sitePC base 2) := by
    simp [s2, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc]
  have pointer2 : (prepared base 2 s2).regs.get? .x12 = some c := by
    simpa [s2, s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pc'
  obtain ⟨h2, f2⟩ := f1.load_2 boundary valid loaded even pc2 ac lc pointer2
  have l2 : LocalReplay base (PeerSafe p base inputs output) _ [siteAt 2] _ :=
    .next h2 (by
      intro peer byte safe
      exact load_2_peer (boundary.rebase f1.stable) safe.ordinary safe.code valid (f1.image_preserved boundary loaded) even ac lc pointer2 (safe.input c lc) pc2) (.done _)
  let s3 := writeAdvanced base 2 s2 .x7 (mappedBytes (p.view s2) c 8)
  have pc3 : s3.regs.get? .PC = some (sitePC base 3) := by
    simp [s3, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have pointer3 : (prepared base 3 s3).regs.get? .x13 = some d := by
    simpa [s3, s2, s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pd
  obtain ⟨h3, f3⟩ := f2.load_3 boundary valid loaded even pc3 ad ld pointer3
  have l3 : LocalReplay base (PeerSafe p base inputs output) _ [siteAt 3] _ :=
    .next h3 (by
      intro peer byte safe
      exact load_3_peer (boundary.rebase f2.stable) safe.ordinary safe.code valid (f2.image_preserved boundary loaded) even ad ld pointer3 (safe.input d ld) pc3) (.done _)
  let s4 := writeAdvanced base 3 s3 .x28 (mappedBytes (p.view s3) d 8)
  refine ⟨s4, ?_, f3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (((l0.trans l1).trans l2).trans l3)
  all_goals simp [s4, s3, s2, s1, writeAdvanced, prepared, put, Placement.view,
    Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel

end Libp2p.YamuxHeader.RISCV64
