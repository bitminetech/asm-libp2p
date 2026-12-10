import Models.YamuxHeaderRISCV64Trace
import Proofs.YamuxHeaderRISCV64Boundary
import Proofs.YamuxHeaderRISCV64Reference

set_option linter.unusedSimpArgs false

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem ObservedReplay.toReplay {base : Address} {s t : Machine}
    {events : List Site} {trace : List Observation} (run : ObservedReplay base s events trace t) :
    Replay base s events t := by
  induction run with
  | done => exact .done _
  | next step rest ih => exact step.trans ih

theorem ObservedReplay.trans {base : Address} {s t u : Machine}
    {left right : List Site} {before after : List Observation}
    (front : ObservedReplay base s left before t) (tail : ObservedReplay base t right after u) :
    ObservedReplay base s (left ++ right) (before ++ after) u := by
  induction front with
  | done => exact tail
  | next step rest ih => exact .next step (ih tail)

private theorem ObservedReplay.nextWith {base : Address} {s t u : Machine}
    {site : Site} {tail : List Site} {trace : List Observation} {event : Observation}
    (step : Replay base s [site] t) (observed : observeSite base s site = event)
    (rest : ObservedReplay base t tail trace u) : ObservedReplay base s (site :: tail) (event :: trace) u := by
  subst event
  exact .next step rest

/-- Four independent input words are loaded before the first output byte. -/
theorem load_inputs {p : Placement} {s : Machine} {base : Address}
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
    ∃ t, ObservedReplay base s [siteAt 0, siteAt 1, siteAt 2, siteAt 3]
      ([siteAt 0, siteAt 1, siteAt 2, siteAt 3].map (Observation.ofSite base ⟨a, b, c, d, 0⟩)) t ∧ Frame p output s t ∧
      t.regs.get? .x5 = some (mappedBytes (p.view s) a 8) ∧
      t.regs.get? .x6 = some (mappedBytes (p.view s) b 8) ∧
      t.regs.get? .x7 = some (mappedBytes (p.view s) c 8) ∧
      t.regs.get? .x28 = some (mappedBytes (p.view s) d 8) ∧
      t.regs.get? .PC = some (sitePC base 4) ∧ t.mem = s.mem := by
  let s1 := writeAdvanced base 0 s .x5 (mappedBytes (p.view s) a 8)
  have pointer0 : (prepared base 0 s).regs.get? .x10 = some a := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using pa
  obtain ⟨h0, f0⟩ := (Frame.refl p output s).load_0 boundary valid loaded even pc aa la pointer0
  have pc1 : s1.regs.get? .PC = some (sitePC base 1) := by
    simp [s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width]
  have pointer1 : (prepared base 1 s1).regs.get? .x11 = some b := by
    simpa [s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pb
  obtain ⟨h1, f1⟩ := f0.load_1 boundary valid loaded even pc1 ab lb pointer1
  let s2 := writeAdvanced base 1 s1 .x6 (mappedBytes (p.view s1) b 8)
  have pc2 : s2.regs.get? .PC = some (sitePC base 2) := by
    simp [s2, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc]
  have pointer2 : (prepared base 2 s2).regs.get? .x12 = some c := by
    simpa [s2, s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pc'
  obtain ⟨h2, f2⟩ := f1.load_2 boundary valid loaded even pc2 ac lc pointer2
  let s3 := writeAdvanced base 2 s2 .x7 (mappedBytes (p.view s2) c 8)
  have pc3 : s3.regs.get? .PC = some (sitePC base 3) := by
    simp [s3, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel
  have pointer3 : (prepared base 3 s3).regs.get? .x13 = some d := by
    simpa [s3, s2, s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pd
  obtain ⟨h3, f3⟩ := f2.load_3 boundary valid loaded even pc3 ad ld pointer3
  let s4 := writeAdvanced base 3 s3 .x28 (mappedBytes (p.view s3) d 8)
  refine ⟨s4, ?_, f3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have at1 : s1.regs.get? .x11 = some b := by
      simpa [s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pb
    have at2 : s2.regs.get? .x12 = some c := by
      simpa [s2, s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pc'
    have at3 : s3.regs.get? .x13 = some d := by
      simpa [s3, s2, s1, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert] using pd
    refine ObservedReplay.nextWith h0 ?_ (.nextWith h1 ?_ (.nextWith h2 ?_ (.nextWith h3 ?_ (.done _))))
    · change (⟨base + 0, (s.regs.get? .x10).map (fun a => .read (a + 0#64) 8)⟩ : Observation) = _
      rw [pa]
      change (⟨base + 0, some (.read (a + 0#64) 8)⟩ : Observation) = _
      rw [BitVec.add_zero]
      rfl

    · change (⟨base + 4, (s1.regs.get? .x11).map (fun a => .read (a + 0#64) 8)⟩ : Observation) = _
      rw [at1]
      change (⟨base + 4, some (.read (b + 0#64) 8)⟩ : Observation) = _
      rw [BitVec.add_zero]
      rfl
    · change (⟨base + 8, (s2.regs.get? .x12).map (fun a => .read (a + 0#64) 8)⟩ : Observation) = _
      rw [at2]
      change (⟨base + 8, some (.read (c + 0#64) 8)⟩ : Observation) = _
      rw [BitVec.add_zero]
      rfl
    · change (⟨base + 12, (s3.regs.get? .x13).map (fun a => .read (a + 0#64) 8)⟩ : Observation) = _
      rw [at3]
      change (⟨base + 12, some (.read (d + 0#64) 8)⟩ : Observation) = _
      rw [BitVec.add_zero]
      rfl
  all_goals simp [s4, s3, s2, s1, writeAdvanced, prepared, put, Placement.view,
    Std.ExtDHashMap.get?_insert, sitePC, sequentialTarget, siteAt, sites, Encoding.width, BitVec.add_assoc] <;> decide +kernel

set_option maxHeartbeats 4000000 in
/-- Exact physical RAM effects of the twelve output stores. -/
def outputMemory (p : Placement) (s : Machine) (out : Address)
    (v5 v6 v7 v28 : BitVec 64) :=
  ((((((((((((s.mem.insert (p.physical (out + 0#64)).toNat (0#8)).insert (p.physical (out + 1#64)).toNat (v5.truncate 8)).insert (p.physical (out + 2#64)).toNat ((v6 >>> 8).truncate 8)).insert (p.physical (out + 3#64)).toNat (v6.truncate 8)).insert (p.physical (out + 4#64)).toNat ((v7 >>> 24).truncate 8)).insert (p.physical (out + 5#64)).toNat ((v7 >>> 16).truncate 8)).insert (p.physical (out + 6#64)).toNat ((v7 >>> 8).truncate 8)).insert (p.physical (out + 7#64)).toNat (v7.truncate 8)).insert (p.physical (out + 8#64)).toNat ((v28 >>> 24).truncate 8)).insert (p.physical (out + 9#64)).toNat ((v28 >>> 16).truncate 8)).insert (p.physical (out + 10#64)).toNat ((v28 >>> 8).truncate 8)).insert (p.physical (out + 11#64)).toNat (v28.truncate 8))

/-- Retire the output and return instructions from the stable platform boundary. -/
theorem body_from_loaded {p : Placement} {s t : Machine} {base out target : Address}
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
    ∃ u, ObservedReplay base t
      [siteAt 4, siteAt 5, siteAt 6, siteAt 7, siteAt 8, siteAt 9, siteAt 10,
       siteAt 11, siteAt 12, siteAt 13, siteAt 14, siteAt 15, siteAt 16, siteAt 17,
       siteAt 18, siteAt 19, siteAt 20, siteAt 21, siteAt 22, siteAt 23, siteAt 24]
      ([siteAt 4, siteAt 5, siteAt 6, siteAt 7, siteAt 8, siteAt 9, siteAt 10,
        siteAt 11, siteAt 12, siteAt 13, siteAt 14, siteAt 15, siteAt 16, siteAt 17,
        siteAt 18, siteAt 19, siteAt 20, siteAt 21, siteAt 22, siteAt 23, siteAt 24].map
        (Observation.ofSite base ⟨0, 0, 0, 0, out⟩)) u ∧ Frame p output s u ∧
      u.regs.get? .PC = some target ∧ u.regs.get? .x10 = some 0#64 ∧
      u.mem = outputMemory p t out v5 v6 v7 v28 := by
  have out4 : t.regs.get? .x14 = some out := by
    rw [frame.stable.1.registers .x14 rfl, outReg]
  have ptr4 : (prepared base 4 t).regs.get? .x14 = some out := by
    simpa [prepared, put, Std.ExtDHashMap.get?_insert] using out4
  let t5 := put (patchByte (prepared base 4 t) (p.physical (out + 0#64)) 0#8) .PC (sequentialTarget base 4)
  obtain ⟨h4, f4⟩ := frame.store_zero boundary valid loaded even pc ptr4 (inside 0 (by decide))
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
  refine ⟨t25, ?_, f24, ?_, ?_, ?_⟩
  · refine ObservedReplay.nextWith h4 ?_ (
      .nextWith h5 ?_ (
      .nextWith h6 rfl (
      .nextWith h7 ?_ (
      .nextWith h8 ?_ (
      .nextWith h9 rfl (
      .nextWith h10 ?_ (
      .nextWith h11 rfl (
      .nextWith h12 ?_ (
      .nextWith h13 rfl (
      .nextWith h14 ?_ (
      .nextWith h15 ?_ (
      .nextWith h16 rfl (
      .nextWith h17 ?_ (
      .nextWith h18 rfl (
      .nextWith h19 ?_ (
      .nextWith h20 rfl (
      .nextWith h21 ?_ (
      .nextWith h22 ?_ (
      .nextWith h23 rfl (
      .nextWith h24 rfl (
      .done _)))))))))))))))))))))
    · change (⟨base + 16, (t.regs.get? .x14).map
          (fun a => .write (a + 0#64) 1)⟩ : Observation) = _
      rw [out4]
      rfl
    · change (⟨base + 20, (t5.regs.get? .x14).map
          (fun a => .write (a + 1#64) 1)⟩ : Observation) = _
      rw [out5]
      rfl
    · change (⟨base + 28, (t7.regs.get? .x14).map
          (fun a => .write (a + 2#64) 1)⟩ : Observation) = _
      rw [out7]
      rfl
    · change (⟨base + 32, (t8.regs.get? .x14).map
          (fun a => .write (a + 3#64) 1)⟩ : Observation) = _
      rw [out8]
      rfl
    · change (⟨base + 40, (t10.regs.get? .x14).map
          (fun a => .write (a + 4#64) 1)⟩ : Observation) = _
      rw [out10]
      rfl
    · change (⟨base + 48, (t12.regs.get? .x14).map
          (fun a => .write (a + 5#64) 1)⟩ : Observation) = _
      rw [out12]
      rfl
    · change (⟨base + 56, (t14.regs.get? .x14).map
          (fun a => .write (a + 6#64) 1)⟩ : Observation) = _
      rw [out14]
      rfl
    · change (⟨base + 60, (t15.regs.get? .x14).map
          (fun a => .write (a + 7#64) 1)⟩ : Observation) = _
      rw [out15]
      rfl
    · change (⟨base + 68, (t17.regs.get? .x14).map
          (fun a => .write (a + 8#64) 1)⟩ : Observation) = _
      rw [out17]
      rfl
    · change (⟨base + 76, (t19.regs.get? .x14).map
          (fun a => .write (a + 9#64) 1)⟩ : Observation) = _
      rw [out19]
      rfl
    · change (⟨base + 84, (t21.regs.get? .x14).map
          (fun a => .write (a + 10#64) 1)⟩ : Observation) = _
      rw [out21]
      rfl
    · change (⟨base + 88, (t22.regs.get? .x14).map
          (fun a => .write (a + 11#64) 1)⟩ : Observation) = _
      rw [out22]
      rfl
  · simp [t25, prepared, put, Std.ExtDHashMap.get?_insert]
  · simp [t25, t24, writeAdvanced, prepared, put, Std.ExtDHashMap.get?_insert]
  · rfl

/-- The complete fetched 25-instruction invocation retires and returns success. -/
theorem invocation_retires {p : Placement} {s : Machine} {base out target : Address}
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
    ∃ u, Replay base s sites u ∧ Frame p output s u ∧
      u.regs.get? .PC = some target ∧ u.regs.get? .x10 = some 0#64 := by
  obtain ⟨t, loads, frame, r5, r6, r7, r28, pc4, _⟩ :=
    load_inputs boundary valid loaded even pc a b c d pa pb pc' pd aa ab ac ad la lb lc ld
  obtain ⟨u, body, finalFrame, finalPC, status, _⟩ := body_from_loaded boundary frame valid loaded even
    pc4 outReg linkReg linkAligned _ _ _ _ r5 r6 r7 r28 inside
  refine ⟨u, ?_, finalFrame, finalPC, status⟩
  change Replay base s ([siteAt 0, siteAt 1, siteAt 2, siteAt 3] ++
    [siteAt 4, siteAt 5, siteAt 6, siteAt 7, siteAt 8, siteAt 9, siteAt 10,
     siteAt 11, siteAt 12, siteAt 13, siteAt 14, siteAt 15, siteAt 16, siteAt 17,
     siteAt 18, siteAt 19, siteAt 20, siteAt 21, siteAt 22, siteAt 23, siteAt 24]) u
  exact loads.toReplay.trans body.toReplay

end Libp2p.YamuxHeader.RISCV64
