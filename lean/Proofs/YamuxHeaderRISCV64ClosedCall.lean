import Proofs.YamuxHeaderRISCV64LocalCall

set_option linter.unusedSimpArgs false

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Four independent input words are loaded before the first output byte. -/
theorem load_inputs_closed {p : Placement} {s : Machine} {base : Address}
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
    ∃ t, ClosedReplay base (PeerSafe p base inputs output) s [siteAt 0, siteAt 1, siteAt 2, siteAt 3] t ∧ Frame p output s t ∧
      t.regs.get? .x5 = some (mappedBytes (p.view s) a 8) ∧
      t.regs.get? .x6 = some (mappedBytes (p.view s) b 8) ∧
      t.regs.get? .x7 = some (mappedBytes (p.view s) c 8) ∧
      t.regs.get? .x28 = some (mappedBytes (p.view s) d 8) ∧
      t.regs.get? .PC = some (sitePC base 4) ∧ t.mem = s.mem := by
  let s1 := writeAdvanced base 0 s .x5 (mappedBytes (p.view s) a 8)
  have pointer0 : (prepared base 0 s).regs.get? .x10 = some a := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using pa
  obtain ⟨h0, f0⟩ := (Frame.refl p output s).load_0 boundary valid loaded even pc aa la pointer0
  have l0 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 0] _ :=
    .next (by
      intro writes safe
      exact load_0_peers boundary writes safe valid loaded even aa la pointer0 pc) (.done _)
  have pc1 : s1.regs.get? .PC = some (sitePC base 1) := by
    simp [s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width]
  have pointer1 : (prepared base 1 s1).regs.get? .x11 = some b := by
    simpa [s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pb
  obtain ⟨h1, f1⟩ := f0.load_1 boundary valid loaded even pc1 ab lb pointer1
  have l1 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 1] _ :=
    .next (by
      intro writes safe
      exact load_1_peers (boundary.rebase f0.stable) writes safe valid (f0.image_preserved boundary loaded) even ab lb pointer1 pc1) (.done _)
  let s2 := writeAdvanced base 1 s1 .x6 (mappedBytes (p.view s1) b 8)
  have pc2 : s2.regs.get? .PC = some (sitePC base 2) := by
    simp [s2, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc]
  have pointer2 : (prepared base 2 s2).regs.get? .x12 = some c := by
    simpa [s2, s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pc'
  obtain ⟨h2, f2⟩ := f1.load_2 boundary valid loaded even pc2 ac lc pointer2
  have l2 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 2] _ :=
    .next (by
      intro writes safe
      exact load_2_peers (boundary.rebase f1.stable) writes safe valid (f1.image_preserved boundary loaded) even ac lc pointer2 pc2) (.done _)
  let s3 := writeAdvanced base 2 s2 .x7 (mappedBytes (p.view s2) c 8)
  have pc3 : s3.regs.get? .PC = some (sitePC base 3) := by
    simp [s3, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have pointer3 : (prepared base 3 s3).regs.get? .x13 = some d := by
    simpa [s3, s2, s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pd
  obtain ⟨h3, f3⟩ := f2.load_3 boundary valid loaded even pc3 ad ld pointer3
  have l3 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 3] _ :=
    .next (by
      intro writes safe
      exact load_3_peers (boundary.rebase f2.stable) writes safe valid (f2.image_preserved boundary loaded) even ad ld pointer3 pc3) (.done _)
  let s4 := writeAdvanced base 3 s3 .x28 (mappedBytes (p.view s3) d 8)
  refine ⟨s4, ?_, f3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (((l0.trans l1).trans l2).trans l3)
  all_goals simp [s4, s3, s2, s1, writeAdvanced, prepared, put, Placement.view,
    Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel

/-- Retire the output and return instructions from the stable platform boundary. -/
theorem body_from_loaded_closed {p : Placement} {s t : Machine} {base out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 4))
    (outReg : s.regs.get? .x14 = some out) (linkReg : s.regs.get? .x1 = some target)
    (linkAligned : Sail.BitVec.access target 0 = 0#1)
    (v5 v6 v7 v28 : BitVec 64)
    (r5 : t.regs.get? .x5 = some v5) (r6 : t.regs.get? .x6 = some v6)
    (r7 : t.regs.get? .x7 = some v7) (r28 : t.regs.get? .x28 = some v28)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i)) :
    ∃ u, ClosedReplay base (PeerSafe p base inputs output) t [siteAt 4, siteAt 5, siteAt 6, siteAt 7, siteAt 8,
      siteAt 9, siteAt 10, siteAt 11, siteAt 12, siteAt 13, siteAt 14, siteAt 15,
      siteAt 16, siteAt 17, siteAt 18, siteAt 19, siteAt 20, siteAt 21,
      siteAt 22, siteAt 23, siteAt 24] u ∧ Frame p output s u ∧
      u.regs.get? .PC = some target ∧ u.regs.get? .x10 = some 0#64 ∧
      u.mem = outputMemory p t out v5 v6 v7 v28 := by
  have out4 : t.regs.get? .x14 = some out := by
    rw [frame.stable.1.registers .x14 rfl, outReg]
  have ptr4 : (prepared base 4 t).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out4
  let t5 := put (patchByte (prepared base 4 t) (p.physical (out + 0#64)) 0#8) .PC (sequentialTarget base 4)
  obtain ⟨h4, f4⟩ := frame.store_zero boundary valid loaded even pc ptr4 (inside 0 (by decide))
  have l4 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 4] _ :=
    .next (by
      intro writes safe
      exact store_zero_peers (boundary.rebase frame.stable) writes safe valid (frame.image_preserved boundary loaded) even pc ptr4 (inside 0 (by decide))) (.done _)
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    simp [t5, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_5 : t5.regs.get? .x5 = some v5 := by
    simpa [t5, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5
  have r6_5 : t5.regs.get? .x6 = some v6 := by
    simpa [t5, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6
  have r7_5 : t5.regs.get? .x7 = some v7 := by
    simpa [t5, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7
  have r28_5 : t5.regs.get? .x28 = some v28 := by
    simpa [t5, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28
  have out5 : t5.regs.get? .x14 = some out := by
    rw [f4.stable.1.registers .x14 rfl, outReg]
  have ptr5 : (prepared base 5 t5).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out5
  have known5 : (prepared base 5 t5).regs.get? .x5 = some (v5) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r5_5
  let t6 := put (patchByte (prepared base 5 t5) (p.physical (out + 1#64)) ((v5).truncate 8)) .PC (sequentialTarget base 5)
  obtain ⟨h5, f5⟩ := f4.store_5 boundary valid loaded even (v5) pc5 known5 ptr5 (inside 1 (by decide))
  have l5 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 5] _ :=
    .next (by
      intro writes safe
      exact store_5_peers (boundary.rebase f4.stable) writes safe valid (f4.image_preserved boundary loaded) even v5 pc5 known5 ptr5 (inside 1 (by decide))) (.done _)
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    simp [t6, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_6 : t6.regs.get? .x5 = some v5 := by
    simpa [t6, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_5
  have r6_6 : t6.regs.get? .x6 = some v6 := by
    simpa [t6, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_5
  have r7_6 : t6.regs.get? .x7 = some v7 := by
    simpa [t6, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_5
  have r28_6 : t6.regs.get? .x28 = some v28 := by
    simpa [t6, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_5
  let t7 := writeAdvanced base 6 t6 .x29 (v6 >>> 8)
  obtain ⟨h6, f6⟩ := f5.shift_6 boundary valid loaded even (v6) pc6 r6_6
  have l6 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 6] _ :=
    .next (by
      intro writes safe
      exact shift_6_peers (boundary.rebase f5.stable) writes safe valid (f5.image_preserved boundary loaded) even v6 pc6 r6_6) (.done _)
  have pc7 : t7.regs.get? .PC = some (sitePC base 7) := by
    simp [t7, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_7 : t7.regs.get? .x5 = some v5 := by
    simpa [t7, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_6
  have r6_7 : t7.regs.get? .x6 = some v6 := by
    simpa [t7, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_6
  have r7_7 : t7.regs.get? .x7 = some v7 := by
    simpa [t7, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_6
  have r28_7 : t7.regs.get? .x28 = some v28 := by
    simpa [t7, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_6
  have r29_7 : t7.regs.get? .x29 = some (v6 >>> 8) := by
    simp [t7, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  have out7 : t7.regs.get? .x14 = some out := by
    rw [f6.stable.1.registers .x14 rfl, outReg]
  have ptr7 : (prepared base 7 t7).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out7
  have known7 : (prepared base 7 t7).regs.get? .x29 = some ((v6 >>> 8)) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r29_7
  let t8 := put (patchByte (prepared base 7 t7) (p.physical (out + 2#64)) (((v6 >>> 8)).truncate 8)) .PC (sequentialTarget base 7)
  obtain ⟨h7, f7⟩ := f6.store_7 boundary valid loaded even ((v6 >>> 8)) pc7 known7 ptr7 (inside 2 (by decide))
  have l7 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 7] _ :=
    .next (by
      intro writes safe
      exact store_7_peers (boundary.rebase f6.stable) writes safe valid (f6.image_preserved boundary loaded) even (v6 >>> 8) pc7 known7 ptr7 (inside 2 (by decide))) (.done _)
  have pc8 : t8.regs.get? .PC = some (sitePC base 8) := by
    simp [t8, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_8 : t8.regs.get? .x5 = some v5 := by
    simpa [t8, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_7
  have r6_8 : t8.regs.get? .x6 = some v6 := by
    simpa [t8, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_7
  have r7_8 : t8.regs.get? .x7 = some v7 := by
    simpa [t8, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_7
  have r28_8 : t8.regs.get? .x28 = some v28 := by
    simpa [t8, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_7
  have r29_8 : t8.regs.get? .x29 = some (v6 >>> 8) := by
    simpa [t8, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_7
  have out8 : t8.regs.get? .x14 = some out := by
    rw [f7.stable.1.registers .x14 rfl, outReg]
  have ptr8 : (prepared base 8 t8).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out8
  have known8 : (prepared base 8 t8).regs.get? .x6 = some (v6) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r6_8
  let t9 := put (patchByte (prepared base 8 t8) (p.physical (out + 3#64)) ((v6).truncate 8)) .PC (sequentialTarget base 8)
  obtain ⟨h8, f8⟩ := f7.store_8 boundary valid loaded even (v6) pc8 known8 ptr8 (inside 3 (by decide))
  have l8 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 8] _ :=
    .next (by
      intro writes safe
      exact store_8_peers (boundary.rebase f7.stable) writes safe valid (f7.image_preserved boundary loaded) even v6 pc8 known8 ptr8 (inside 3 (by decide))) (.done _)
  have pc9 : t9.regs.get? .PC = some (sitePC base 9) := by
    simp [t9, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_9 : t9.regs.get? .x5 = some v5 := by
    simpa [t9, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_8
  have r6_9 : t9.regs.get? .x6 = some v6 := by
    simpa [t9, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_8
  have r7_9 : t9.regs.get? .x7 = some v7 := by
    simpa [t9, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_8
  have r28_9 : t9.regs.get? .x28 = some v28 := by
    simpa [t9, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_8
  have r29_9 : t9.regs.get? .x29 = some (v6 >>> 8) := by
    simpa [t9, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_8
  let t10 := writeAdvanced base 9 t9 .x29 (v7 >>> 24)
  obtain ⟨h9, f9⟩ := f8.shift_9 boundary valid loaded even (v7) pc9 r7_9
  have l9 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 9] _ :=
    .next (by
      intro writes safe
      exact shift_9_peers (boundary.rebase f8.stable) writes safe valid (f8.image_preserved boundary loaded) even v7 pc9 r7_9) (.done _)
  have pc10 : t10.regs.get? .PC = some (sitePC base 10) := by
    simp [t10, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_10 : t10.regs.get? .x5 = some v5 := by
    simpa [t10, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_9
  have r6_10 : t10.regs.get? .x6 = some v6 := by
    simpa [t10, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_9
  have r7_10 : t10.regs.get? .x7 = some v7 := by
    simpa [t10, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_9
  have r28_10 : t10.regs.get? .x28 = some v28 := by
    simpa [t10, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_9
  have r29_10 : t10.regs.get? .x29 = some (v7 >>> 24) := by
    simp [t10, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  have out10 : t10.regs.get? .x14 = some out := by
    rw [f9.stable.1.registers .x14 rfl, outReg]
  have ptr10 : (prepared base 10 t10).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out10
  have known10 : (prepared base 10 t10).regs.get? .x29 = some ((v7 >>> 24)) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r29_10
  let t11 := put (patchByte (prepared base 10 t10) (p.physical (out + 4#64)) (((v7 >>> 24)).truncate 8)) .PC (sequentialTarget base 10)
  obtain ⟨h10, f10⟩ := f9.store_10 boundary valid loaded even ((v7 >>> 24)) pc10 known10 ptr10 (inside 4 (by decide))
  have l10 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 10] _ :=
    .next (by
      intro writes safe
      exact store_10_peers (boundary.rebase f9.stable) writes safe valid (f9.image_preserved boundary loaded) even (v7 >>> 24) pc10 known10 ptr10 (inside 4 (by decide))) (.done _)
  have pc11 : t11.regs.get? .PC = some (sitePC base 11) := by
    simp [t11, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_11 : t11.regs.get? .x5 = some v5 := by
    simpa [t11, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_10
  have r6_11 : t11.regs.get? .x6 = some v6 := by
    simpa [t11, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_10
  have r7_11 : t11.regs.get? .x7 = some v7 := by
    simpa [t11, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_10
  have r28_11 : t11.regs.get? .x28 = some v28 := by
    simpa [t11, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_10
  have r29_11 : t11.regs.get? .x29 = some (v7 >>> 24) := by
    simpa [t11, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_10
  let t12 := writeAdvanced base 11 t11 .x29 (v7 >>> 16)
  obtain ⟨h11, f11⟩ := f10.shift_11 boundary valid loaded even (v7) pc11 r7_11
  have l11 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 11] _ :=
    .next (by
      intro writes safe
      exact shift_11_peers (boundary.rebase f10.stable) writes safe valid (f10.image_preserved boundary loaded) even v7 pc11 r7_11) (.done _)
  have pc12 : t12.regs.get? .PC = some (sitePC base 12) := by
    simp [t12, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_12 : t12.regs.get? .x5 = some v5 := by
    simpa [t12, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_11
  have r6_12 : t12.regs.get? .x6 = some v6 := by
    simpa [t12, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_11
  have r7_12 : t12.regs.get? .x7 = some v7 := by
    simpa [t12, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_11
  have r28_12 : t12.regs.get? .x28 = some v28 := by
    simpa [t12, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_11
  have r29_12 : t12.regs.get? .x29 = some (v7 >>> 16) := by
    simp [t12, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  have out12 : t12.regs.get? .x14 = some out := by
    rw [f11.stable.1.registers .x14 rfl, outReg]
  have ptr12 : (prepared base 12 t12).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out12
  have known12 : (prepared base 12 t12).regs.get? .x29 = some ((v7 >>> 16)) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r29_12
  let t13 := put (patchByte (prepared base 12 t12) (p.physical (out + 5#64)) (((v7 >>> 16)).truncate 8)) .PC (sequentialTarget base 12)
  obtain ⟨h12, f12⟩ := f11.store_12 boundary valid loaded even ((v7 >>> 16)) pc12 known12 ptr12 (inside 5 (by decide))
  have l12 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 12] _ :=
    .next (by
      intro writes safe
      exact store_12_peers (boundary.rebase f11.stable) writes safe valid (f11.image_preserved boundary loaded) even (v7 >>> 16) pc12 known12 ptr12 (inside 5 (by decide))) (.done _)
  have pc13 : t13.regs.get? .PC = some (sitePC base 13) := by
    simp [t13, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_13 : t13.regs.get? .x5 = some v5 := by
    simpa [t13, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_12
  have r6_13 : t13.regs.get? .x6 = some v6 := by
    simpa [t13, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_12
  have r7_13 : t13.regs.get? .x7 = some v7 := by
    simpa [t13, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_12
  have r28_13 : t13.regs.get? .x28 = some v28 := by
    simpa [t13, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_12
  have r29_13 : t13.regs.get? .x29 = some (v7 >>> 16) := by
    simpa [t13, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_12
  let t14 := writeAdvanced base 13 t13 .x29 (v7 >>> 8)
  obtain ⟨h13, f13⟩ := f12.shift_13 boundary valid loaded even (v7) pc13 r7_13
  have l13 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 13] _ :=
    .next (by
      intro writes safe
      exact shift_13_peers (boundary.rebase f12.stable) writes safe valid (f12.image_preserved boundary loaded) even v7 pc13 r7_13) (.done _)
  have pc14 : t14.regs.get? .PC = some (sitePC base 14) := by
    simp [t14, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_14 : t14.regs.get? .x5 = some v5 := by
    simpa [t14, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_13
  have r6_14 : t14.regs.get? .x6 = some v6 := by
    simpa [t14, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_13
  have r7_14 : t14.regs.get? .x7 = some v7 := by
    simpa [t14, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_13
  have r28_14 : t14.regs.get? .x28 = some v28 := by
    simpa [t14, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_13
  have r29_14 : t14.regs.get? .x29 = some (v7 >>> 8) := by
    simp [t14, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  have out14 : t14.regs.get? .x14 = some out := by
    rw [f13.stable.1.registers .x14 rfl, outReg]
  have ptr14 : (prepared base 14 t14).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out14
  have known14 : (prepared base 14 t14).regs.get? .x29 = some ((v7 >>> 8)) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r29_14
  let t15 := put (patchByte (prepared base 14 t14) (p.physical (out + 6#64)) (((v7 >>> 8)).truncate 8)) .PC (sequentialTarget base 14)
  obtain ⟨h14, f14⟩ := f13.store_14 boundary valid loaded even ((v7 >>> 8)) pc14 known14 ptr14 (inside 6 (by decide))
  have l14 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 14] _ :=
    .next (by
      intro writes safe
      exact store_14_peers (boundary.rebase f13.stable) writes safe valid (f13.image_preserved boundary loaded) even (v7 >>> 8) pc14 known14 ptr14 (inside 6 (by decide))) (.done _)
  have pc15 : t15.regs.get? .PC = some (sitePC base 15) := by
    simp [t15, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_15 : t15.regs.get? .x5 = some v5 := by
    simpa [t15, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_14
  have r6_15 : t15.regs.get? .x6 = some v6 := by
    simpa [t15, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_14
  have r7_15 : t15.regs.get? .x7 = some v7 := by
    simpa [t15, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_14
  have r28_15 : t15.regs.get? .x28 = some v28 := by
    simpa [t15, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_14
  have r29_15 : t15.regs.get? .x29 = some (v7 >>> 8) := by
    simpa [t15, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_14
  have out15 : t15.regs.get? .x14 = some out := by
    rw [f14.stable.1.registers .x14 rfl, outReg]
  have ptr15 : (prepared base 15 t15).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out15
  have known15 : (prepared base 15 t15).regs.get? .x7 = some (v7) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r7_15
  let t16 := put (patchByte (prepared base 15 t15) (p.physical (out + 7#64)) ((v7).truncate 8)) .PC (sequentialTarget base 15)
  obtain ⟨h15, f15⟩ := f14.store_15 boundary valid loaded even (v7) pc15 known15 ptr15 (inside 7 (by decide))
  have l15 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 15] _ :=
    .next (by
      intro writes safe
      exact store_15_peers (boundary.rebase f14.stable) writes safe valid (f14.image_preserved boundary loaded) even v7 pc15 known15 ptr15 (inside 7 (by decide))) (.done _)
  have pc16 : t16.regs.get? .PC = some (sitePC base 16) := by
    simp [t16, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_16 : t16.regs.get? .x5 = some v5 := by
    simpa [t16, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_15
  have r6_16 : t16.regs.get? .x6 = some v6 := by
    simpa [t16, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_15
  have r7_16 : t16.regs.get? .x7 = some v7 := by
    simpa [t16, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_15
  have r28_16 : t16.regs.get? .x28 = some v28 := by
    simpa [t16, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_15
  have r29_16 : t16.regs.get? .x29 = some (v7 >>> 8) := by
    simpa [t16, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_15
  let t17 := writeAdvanced base 16 t16 .x29 (v28 >>> 24)
  obtain ⟨h16, f16⟩ := f15.shift_16 boundary valid loaded even (v28) pc16 r28_16
  have l16 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 16] _ :=
    .next (by
      intro writes safe
      exact shift_16_peers (boundary.rebase f15.stable) writes safe valid (f15.image_preserved boundary loaded) even v28 pc16 r28_16) (.done _)
  have pc17 : t17.regs.get? .PC = some (sitePC base 17) := by
    simp [t17, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_17 : t17.regs.get? .x5 = some v5 := by
    simpa [t17, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_16
  have r6_17 : t17.regs.get? .x6 = some v6 := by
    simpa [t17, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_16
  have r7_17 : t17.regs.get? .x7 = some v7 := by
    simpa [t17, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_16
  have r28_17 : t17.regs.get? .x28 = some v28 := by
    simpa [t17, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_16
  have r29_17 : t17.regs.get? .x29 = some (v28 >>> 24) := by
    simp [t17, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  have out17 : t17.regs.get? .x14 = some out := by
    rw [f16.stable.1.registers .x14 rfl, outReg]
  have ptr17 : (prepared base 17 t17).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out17
  have known17 : (prepared base 17 t17).regs.get? .x29 = some ((v28 >>> 24)) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r29_17
  let t18 := put (patchByte (prepared base 17 t17) (p.physical (out + 8#64)) (((v28 >>> 24)).truncate 8)) .PC (sequentialTarget base 17)
  obtain ⟨h17, f17⟩ := f16.store_17 boundary valid loaded even ((v28 >>> 24)) pc17 known17 ptr17 (inside 8 (by decide))
  have l17 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 17] _ :=
    .next (by
      intro writes safe
      exact store_17_peers (boundary.rebase f16.stable) writes safe valid (f16.image_preserved boundary loaded) even (v28 >>> 24) pc17 known17 ptr17 (inside 8 (by decide))) (.done _)
  have pc18 : t18.regs.get? .PC = some (sitePC base 18) := by
    simp [t18, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_18 : t18.regs.get? .x5 = some v5 := by
    simpa [t18, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_17
  have r6_18 : t18.regs.get? .x6 = some v6 := by
    simpa [t18, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_17
  have r7_18 : t18.regs.get? .x7 = some v7 := by
    simpa [t18, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_17
  have r28_18 : t18.regs.get? .x28 = some v28 := by
    simpa [t18, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_17
  have r29_18 : t18.regs.get? .x29 = some (v28 >>> 24) := by
    simpa [t18, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_17
  let t19 := writeAdvanced base 18 t18 .x29 (v28 >>> 16)
  obtain ⟨h18, f18⟩ := f17.shift_18 boundary valid loaded even (v28) pc18 r28_18
  have l18 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 18] _ :=
    .next (by
      intro writes safe
      exact shift_18_peers (boundary.rebase f17.stable) writes safe valid (f17.image_preserved boundary loaded) even v28 pc18 r28_18) (.done _)
  have pc19 : t19.regs.get? .PC = some (sitePC base 19) := by
    simp [t19, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_19 : t19.regs.get? .x5 = some v5 := by
    simpa [t19, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_18
  have r6_19 : t19.regs.get? .x6 = some v6 := by
    simpa [t19, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_18
  have r7_19 : t19.regs.get? .x7 = some v7 := by
    simpa [t19, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_18
  have r28_19 : t19.regs.get? .x28 = some v28 := by
    simpa [t19, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_18
  have r29_19 : t19.regs.get? .x29 = some (v28 >>> 16) := by
    simp [t19, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  have out19 : t19.regs.get? .x14 = some out := by
    rw [f18.stable.1.registers .x14 rfl, outReg]
  have ptr19 : (prepared base 19 t19).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out19
  have known19 : (prepared base 19 t19).regs.get? .x29 = some ((v28 >>> 16)) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r29_19
  let t20 := put (patchByte (prepared base 19 t19) (p.physical (out + 9#64)) (((v28 >>> 16)).truncate 8)) .PC (sequentialTarget base 19)
  obtain ⟨h19, f19⟩ := f18.store_19 boundary valid loaded even ((v28 >>> 16)) pc19 known19 ptr19 (inside 9 (by decide))
  have l19 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 19] _ :=
    .next (by
      intro writes safe
      exact store_19_peers (boundary.rebase f18.stable) writes safe valid (f18.image_preserved boundary loaded) even (v28 >>> 16) pc19 known19 ptr19 (inside 9 (by decide))) (.done _)
  have pc20 : t20.regs.get? .PC = some (sitePC base 20) := by
    simp [t20, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_20 : t20.regs.get? .x5 = some v5 := by
    simpa [t20, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_19
  have r6_20 : t20.regs.get? .x6 = some v6 := by
    simpa [t20, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_19
  have r7_20 : t20.regs.get? .x7 = some v7 := by
    simpa [t20, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_19
  have r28_20 : t20.regs.get? .x28 = some v28 := by
    simpa [t20, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_19
  have r29_20 : t20.regs.get? .x29 = some (v28 >>> 16) := by
    simpa [t20, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_19
  let t21 := writeAdvanced base 20 t20 .x29 (v28 >>> 8)
  obtain ⟨h20, f20⟩ := f19.shift_20 boundary valid loaded even (v28) pc20 r28_20
  have l20 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 20] _ :=
    .next (by
      intro writes safe
      exact shift_20_peers (boundary.rebase f19.stable) writes safe valid (f19.image_preserved boundary loaded) even v28 pc20 r28_20) (.done _)
  have pc21 : t21.regs.get? .PC = some (sitePC base 21) := by
    simp [t21, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_21 : t21.regs.get? .x5 = some v5 := by
    simpa [t21, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_20
  have r6_21 : t21.regs.get? .x6 = some v6 := by
    simpa [t21, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_20
  have r7_21 : t21.regs.get? .x7 = some v7 := by
    simpa [t21, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_20
  have r28_21 : t21.regs.get? .x28 = some v28 := by
    simpa [t21, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_20
  have r29_21 : t21.regs.get? .x29 = some (v28 >>> 8) := by
    simp [t21, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  have out21 : t21.regs.get? .x14 = some out := by
    rw [f20.stable.1.registers .x14 rfl, outReg]
  have ptr21 : (prepared base 21 t21).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out21
  have known21 : (prepared base 21 t21).regs.get? .x29 = some ((v28 >>> 8)) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r29_21
  let t22 := put (patchByte (prepared base 21 t21) (p.physical (out + 10#64)) (((v28 >>> 8)).truncate 8)) .PC (sequentialTarget base 21)
  obtain ⟨h21, f21⟩ := f20.store_21 boundary valid loaded even ((v28 >>> 8)) pc21 known21 ptr21 (inside 10 (by decide))
  have l21 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 21] _ :=
    .next (by
      intro writes safe
      exact store_21_peers (boundary.rebase f20.stable) writes safe valid (f20.image_preserved boundary loaded) even (v28 >>> 8) pc21 known21 ptr21 (inside 10 (by decide))) (.done _)
  have pc22 : t22.regs.get? .PC = some (sitePC base 22) := by
    simp [t22, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_22 : t22.regs.get? .x5 = some v5 := by
    simpa [t22, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_21
  have r6_22 : t22.regs.get? .x6 = some v6 := by
    simpa [t22, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_21
  have r7_22 : t22.regs.get? .x7 = some v7 := by
    simpa [t22, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_21
  have r28_22 : t22.regs.get? .x28 = some v28 := by
    simpa [t22, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_21
  have r29_22 : t22.regs.get? .x29 = some (v28 >>> 8) := by
    simpa [t22, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_21
  have out22 : t22.regs.get? .x14 = some out := by
    rw [f21.stable.1.registers .x14 rfl, outReg]
  have ptr22 : (prepared base 22 t22).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out22
  have known22 : (prepared base 22 t22).regs.get? .x28 = some (v28) := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using r28_22
  let t23 := put (patchByte (prepared base 22 t22) (p.physical (out + 11#64)) ((v28).truncate 8)) .PC (sequentialTarget base 22)
  obtain ⟨h22, f22⟩ := f21.store_22 boundary valid loaded even (v28) pc22 known22 ptr22 (inside 11 (by decide))
  have l22 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 22] _ :=
    .next (by
      intro writes safe
      exact store_22_peers (boundary.rebase f21.stable) writes safe valid (f21.image_preserved boundary loaded) even v28 pc22 known22 ptr22 (inside 11 (by decide))) (.done _)
  have pc23 : t23.regs.get? .PC = some (sitePC base 23) := by
    simp [t23, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_23 : t23.regs.get? .x5 = some v5 := by
    simpa [t23, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_22
  have r6_23 : t23.regs.get? .x6 = some v6 := by
    simpa [t23, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_22
  have r7_23 : t23.regs.get? .x7 = some v7 := by
    simpa [t23, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_22
  have r28_23 : t23.regs.get? .x28 = some v28 := by
    simpa [t23, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_22
  have r29_23 : t23.regs.get? .x29 = some (v28 >>> 8) := by
    simpa [t23, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_22
  let t24 := writeAdvanced base 23 t23 .x10 0#64
  obtain ⟨h23, f23⟩ := f22.zero boundary valid loaded even pc23
  have l23 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 23] _ :=
    .next (by
      intro writes safe
      exact zero_peers (boundary.rebase f22.stable) writes safe valid (f22.image_preserved boundary loaded) even pc23) (.done _)
  have pc24 : t24.regs.get? .PC = some (sitePC base 24) := by
    simp [t24, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert,
      sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have r5_24 : t24.regs.get? .x5 = some v5 := by
    simpa [t24, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r5_23
  have r6_24 : t24.regs.get? .x6 = some v6 := by
    simpa [t24, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r6_23
  have r7_24 : t24.regs.get? .x7 = some v7 := by
    simpa [t24, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r7_23
  have r28_24 : t24.regs.get? .x28 = some v28 := by
    simpa [t24, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r28_23
  have r29_24 : t24.regs.get? .x29 = some (v28 >>> 8) := by
    simpa [t24, writeAdvanced, prepared, put, patchByte, Std.ExtDHashMap.get?_insert] using r29_23
  have link24 : t24.regs.get? .x1 = some target := by
    rw [f23.stable.1.registers .x1 rfl, linkReg]
  let t25 := put (put (prepared base 24 t24) .nextPC target) .PC target
  obtain ⟨h24, f24⟩ := f23.return_ boundary valid loaded even target pc24 link24 linkAligned
  have l24 : ClosedReplay base (PeerSafe p base inputs output) _ [siteAt 24] _ :=
    .next (by
      intro writes safe
      exact return_peers (boundary.rebase f23.stable) writes safe valid (f23.image_preserved boundary loaded) even pc24 link24 linkAligned) (.done _)
  refine ⟨t25, ?_, f24, ?_, ?_, ?_⟩
  · exact ((((((((((((((((((((l4.trans l5).trans l6).trans l7).trans l8).trans l9).trans l10).trans l11).trans l12).trans l13).trans l14).trans l15).trans l16).trans l17).trans l18).trans l19).trans l20).trans l21).trans l22).trans l23).trans l24)
  · simp [t25, prepared, put, Std.ExtDHashMap.get?_insert]
  · simp [t25, t24, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  · rfl

theorem invocation_closed_refines {p : Placement} {s : Machine} {base out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (a b c d : Address)
    (pa : s.regs.get? .x10 = some a) (pb : s.regs.get? .x11 = some b)
    (pc' : s.regs.get? .x12 = some c) (pd : s.regs.get? .x13 = some d)
    (outReg : s.regs.get? .x14 = some out) (linkReg : s.regs.get? .x1 = some target)
    (linkAligned : Sail.BitVec.access target 0 = 0#1)
    (aa : a.toNat % 8 = 0) (ab : b.toNat % 8 = 0)
    (ac : c.toNat % 8 = 0) (ad : d.toNat % 8 = 0)
    (la : ∃ r ∈ inputs, Span r a 8) (lb : ∃ r ∈ inputs, Span r b 8)
    (lc : ∃ r ∈ inputs, Span r c 8) (ld : ∃ r ∈ inputs, Span r d 8)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i)) :
    ∃ u, ClosedReplay base (PeerSafe p base inputs output) s sites u ∧ Frame p output s u ∧
      u.regs.get? .PC = some target ∧ u.regs.get? .x10 = some 0#64 ∧
      ∀ i, i < 12 → (p.view u).byteAt (out + BitVec.ofNat 64 i) =
        ((fromWords (UInt64.ofBitVec (mappedBytes (p.view s) a 8))
          (UInt64.ofBitVec (mappedBytes (p.view s) b 8))
          (UInt64.ofBitVec (mappedBytes (p.view s) c 8))
          (UInt64.ofBitVec (mappedBytes (p.view s) d 8))).map UInt8.toBitVec)[i]! := by
  obtain ⟨t, loads, frame, r5, r6, r7, r28, pc4, _⟩ :=
    load_inputs_closed boundary valid loaded even pc a b c d pa pb pc' pd aa ab ac ad la lb lc ld
  obtain ⟨u, body, finalFrame, finalPC, status, outputMem⟩ := body_from_loaded_closed boundary frame
    valid loaded even pc4 outReg linkReg linkAligned _ _ _ _ r5 r6 r7 r28 inside
  refine ⟨u, ?_, finalFrame, finalPC, status, ?_⟩
  · change ClosedReplay base (PeerSafe p base inputs output) s ([siteAt 0, siteAt 1, siteAt 2, siteAt 3] ++
      [siteAt 4, siteAt 5, siteAt 6, siteAt 7, siteAt 8, siteAt 9, siteAt 10,
       siteAt 11, siteAt 12, siteAt 13, siteAt 14, siteAt 15, siteAt 16, siteAt 17,
       siteAt 18, siteAt 19, siteAt 20, siteAt 21, siteAt 22, siteAt 23, siteAt 24]) u
    exact loads.trans body
  · intro i bound
    have byte := outputMemory_bytes boundary inside t (mappedBytes (p.view s) a 8)
      (mappedBytes (p.view s) b 8) (mappedBytes (p.view s) c 8) (mappedBytes (p.view s) d 8) i bound
    rw [← outputMem] at byte
    change (u.mem[(p.physical (out + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [byte, expectedBytes_eq_reference]
    rfl

theorem view_peers (p : Placement) (s : Machine) (address : Address)
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, p.physical address ≠ w.1) :
    (p.view (applyPeerWrites s writes)).byteAt address = (p.view s).byteAt address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, p.physical address ≠ v.1 := by
      intro v mem; exact apart v (by simp [mem])
    change (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)).byteAt address = _
    rw [ih _ tail, view_patch_peer p s w.1 address w.2 head]

theorem peers_memory_outside (s : Machine) (physical : Address)
    (writes : List (Address × BitVec 8)) (outside : ∀ w ∈ writes, w.1 ≠ physical) :
    (applyPeerWrites s writes).mem[physical.toNat]? = s.mem[physical.toNat]? := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    have head : w.1.toNat ≠ physical.toNat := fun eq => outside w (by simp) (BitVec.eq_of_toNat_eq eq)
    have tail : ∀ v ∈ rest, v.1 ≠ physical := by intro v mem; exact outside v (by simp [mem])
    change (applyPeerWrites (patchByte s w.1 w.2) rest).mem[physical.toNat]? = _
    rw [ih _ tail]
    simp [patchByte, Std.ExtHashMap.getElem?_insert, head]

/-- Every finite schedule of permitted ordinary peer writes at all 26
instruction boundaries preserves the EthLib output, return and status. -/
theorem invocation_concurrent_refines {p : Placement} {s : Machine} {base out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (a b c d : Address)
    (pa : s.regs.get? .x10 = some a) (pb : s.regs.get? .x11 = some b)
    (pc' : s.regs.get? .x12 = some c) (pd : s.regs.get? .x13 = some d)
    (outReg : s.regs.get? .x14 = some out) (linkReg : s.regs.get? .x1 = some target)
    (linkAligned : Sail.BitVec.access target 0 = 0#1)
    (aa : a.toNat % 8 = 0) (ab : b.toNat % 8 = 0)
    (ac : c.toNat % 8 = 0) (ad : d.toNat % 8 = 0)
    (la : ∃ r ∈ inputs, Span r a 8) (lb : ∃ r ∈ inputs, Span r b 8)
    (lc : ∃ r ∈ inputs, Span r c 8) (ld : ∃ r ∈ inputs, Span r d 8)
    (inside : ∀ i, i < 12 → output.Contains (out + BitVec.ofNat 64 i))
    (slots : List (List (Address × BitVec 8))) (size : slots.length = 26)
    (allowed : ∀ w ∈ slots.flatten, PeerSafe p base inputs output w.1) :
    ∃ u, Interleaves base (PeerSafe p base inputs output) s sites (applyPeerWrites u slots.flatten) ∧
      (applyPeerWrites u slots.flatten).regs.get? .PC = some target ∧
      (applyPeerWrites u slots.flatten).regs.get? .x10 = some 0#64 ∧
      (∀ r, volatile r = false → (applyPeerWrites u slots.flatten).regs.get? r = s.regs.get? r) ∧
      (applyPeerWrites u slots.flatten).tags = s.tags ∧
      (applyPeerWrites u slots.flatten).sailOutput = s.sailOutput ∧
      (applyPeerWrites u slots.flatten).cycleCount = s.cycleCount ∧
      (applyPeerWrites u slots.flatten).choiceState = s.choiceState ∧
      (∀ physical, ¬OutputBacking p output physical →
        (∀ w ∈ slots.flatten, w.1 ≠ physical) →
        (applyPeerWrites u slots.flatten).mem[physical.toNat]? = s.mem[physical.toNat]?) ∧
      ∀ i, i < 12 → (p.view (applyPeerWrites u slots.flatten)).byteAt (out + BitVec.ofNat 64 i) =
        ((fromWords (UInt64.ofBitVec (mappedBytes (p.view s) a 8))
          (UInt64.ofBitVec (mappedBytes (p.view s) b 8))
          (UInt64.ofBitVec (mappedBytes (p.view s) c 8))
          (UInt64.ofBitVec (mappedBytes (p.view s) d 8))).map UInt8.toBitVec)[i]! := by
  obtain ⟨u, run, frame, finalPC, status, outputBytes⟩ := invocation_closed_refines boundary valid loaded even
    pc a b c d pa pb pc' pd outReg linkReg linkAligned aa ab ac ad la lb lc ld inside
  have count : slots.length = sites.length + 1 := by simpa [sites] using size
  have stable := frame.stable.trans
    (peer_batch_stable p u slots.flatten (fun w member => (allowed w member).ordinary))
  refine ⟨u, run.schedule slots count allowed, ?_, ?_, stable.1.registers,
    stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices, ?_, ?_⟩
  · simpa [apply_peers_registers] using finalPC
  · simpa [apply_peers_registers] using status
  · intro physical noOutput noPeer
    rw [peers_memory_outside u physical slots.flatten noPeer]
    exact frame.outside physical noOutput
  · intro i bound
    rw [view_peers p u _ slots.flatten (by
      intro w member
      exact ((allowed w member).output _ (inside i bound)).symm)]
    exact outputBytes i bound

end Libp2p.YamuxHeader.RISCV64
