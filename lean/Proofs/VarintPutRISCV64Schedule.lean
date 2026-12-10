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


theorem Frame.setup_closed {p : Placement} {s : Machine} {base input out : Address}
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
    let four := writeAdvanced base 3 three .x13 (out + 8#64)
    let five := writeAdvanced base 4 four .x14 128#64
    ClosedReplay base (PeerSafe p base input out) s [siteAt 0, siteAt 1, siteAt 2, siteAt 3, siteAt 4] five ∧
      Frame p output s five ∧ five.regs.get? .PC = some (sitePC base 5) ∧
      five.regs.get? .x12 = some value ∧ five.regs.get? .x13 = some (out + 8#64) ∧
      five.regs.get? .x14 = some 128#64 ∧ five.regs.get? .x11 = some out := by
  dsimp only
  let value := mappedBytes (p.view (Libp2p.VarintPut.RISCV64.prepared base 0 s)) input 8
  let one := writeAdvanced base 0 s .x12 value
  let two := clearState base 1 one (p.physical (out + 8#64))
  let three := clearState base 2 two (p.physical (out + 16#64))
  let four := writeAdvanced base 3 three .x13 (out + 8#64)
  let five := writeAdvanced base 4 four .x14 128#64
  obtain ⟨r0, f0⟩ := Frame.setup_prefix_closed boundary valid loaded even pc inPtr outPtr readable inAligned
    first firstAligned second secondAligned
  have pc3 : three.regs.get? .PC = some (sitePC base 3) := by
    have h := clearState_pc base 2 two (p.physical (out + 16#64))
    simpa [three, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have out3 : three.regs.get? .x11 = some out := by
    rw [clearState_read_other _ _ _ _ _ (by decide) (by decide), clearState_read_other _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact outPtr
  have out3q : (Libp2p.VarintPut.RISCV64.prepared base 3 three).regs.get? .x11 = some out := by
    rw [prepared_read_other _ _ _ _ (by decide), out3]
  obtain ⟨r3, f3⟩ := f0.cursor boundary valid loaded even pc3 out out3q
  have pc4 : four.regs.get? .PC = some (sitePC base 4) := by
    have h := writeAdvanced_pc base 3 three .x13 (out + 8#64)
    simpa [four, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  obtain ⟨r4, f4⟩ := f3.threshold boundary valid loaded even pc4
  have pc5 : five.regs.get? .PC = some (sitePC base 5) := by
    have h := writeAdvanced_pc base 4 four .x14 128#64
    simpa [five, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have v3 : three.regs.get? .x12 = some value := by
    rw [clearState_read_other _ _ _ _ _ (by decide) (by decide), clearState_read_other _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have v5 : five.regs.get? .x12 = some value := by
    rw [writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), v3]
  have cursor5 : five.regs.get? .x13 = some (out + 8#64) := by
    rw [writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have threshold5 : five.regs.get? .x14 = some 128#64 := writeAdvanced_read_same _ _ _ _ _ (by decide)
  have output5 : five.regs.get? .x11 = some out := by
    rw [writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), out3]
  have c3 := cursor_closed (input := input) (out := out) (boundary.rebase f0.stable) valid
    (f0.image_preserved boundary loaded) even pc3 out out3q
  have c4 := threshold_closed (input := input) (out := out) (boundary.rebase f3.stable) valid
    (f3.image_preserved boundary loaded) even pc4
  exact ⟨r0.trans (c3.trans c4), f4, pc5, v5, cursor5, threshold5, output5⟩

theorem Frame.continued_store_prefix_closed {p : Placement} {s t : Machine} {base cursor value input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (more : 128 ≤ value.toNat)
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) (inside : output.Contains cursor)
    (slot : ∃ i, i < 24 ∧ cursor = out + BitVec.ofNat 64 i) :
    let one := advanceOnly base 5 t
    let two := writeAdvanced base 6 one .x10 (value ||| 128#64)
    let three := byteState base 7 two (p.physical cursor) ((value ||| 128#64).truncate 8)
    ClosedReplay base (PeerSafe p base input out) t [siteAt 5, siteAt 6, siteAt 7] three ∧ Frame p output s three ∧
      three.regs.get? .PC = some (sitePC base 8) ∧ three.regs.get? .x12 = some value ∧
      three.regs.get? .x13 = some cursor ∧ three.regs.get? .x14 = some 128#64 := by
  dsimp only
  let one := advanceOnly base 5 t
  let two := writeAdvanced base 6 one .x10 (value ||| 128#64)
  let three := byteState base 7 two (p.physical cursor) ((value ||| 128#64).truncate 8)
  have vq : (Libp2p.VarintPut.RISCV64.prepared base 5 t).regs.get? .x12 = some value := by
    rw [prepared_read_other _ _ _ _ (by decide), atValue]
  have tq : (Libp2p.VarintPut.RISCV64.prepared base 5 t).regs.get? .x14 = some 128#64 := by
    rw [prepared_read_other _ _ _ _ (by decide), atThreshold]
  have branch := frame.branch boundary valid loaded even pc value vq tq
  have notLast : ¬ value.toNat < 128 := by omega
  have first : Replay base t [siteAt 5] one ∧ Frame p output s one := by
    simpa [notLast, one, advanceOnly] using branch
  have pc6 : one.regs.get? .PC = some (sitePC base 6) := by
    have h := advanceOnly_pc base 5 t
    simpa [one, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have v6 : (Libp2p.VarintPut.RISCV64.prepared base 6 one).regs.get? .x12 = some value := by
    rw [prepared_read_other _ _ _ _ (by decide), advanceOnly_read _ _ _ _ (by decide) (by decide), atValue]
  obtain ⟨r6, f6⟩ := first.2.continue_byte boundary valid loaded even pc6 value v6
  have pc7 : two.regs.get? .PC = some (sitePC base 7) := by
    have h := writeAdvanced_pc base 6 one .x10 (value ||| 128#64)
    simpa [two, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have cursor7 : (Libp2p.VarintPut.RISCV64.prepared base 7 two).regs.get? .x13 = some cursor := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceOnly_read _ _ _ _ (by decide) (by decide), atCursor]
  have x10 : (Libp2p.VarintPut.RISCV64.prepared base 7 two).regs.get? .x10 = some (value ||| 128#64) := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have read := read_x10 _ _ x10
  obtain ⟨r7, f7⟩ := f6.store_continued boundary valid loaded even pc7 cursor7 read inside
  have pc8 : three.regs.get? .PC = some (sitePC base 8) := by
    have h := byteState_pc base 7 two (p.physical cursor) ((value ||| 128#64).truncate 8)
    simpa [three, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have v8 : three.regs.get? .x12 = some value := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceOnly_read _ _ _ _ (by decide) (by decide), atValue]
  have cursor8 : three.regs.get? .x13 = some cursor := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceOnly_read _ _ _ _ (by decide) (by decide), atCursor]
  have thresh8 : three.regs.get? .x14 = some 128#64 := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceOnly_read _ _ _ _ (by decide) (by decide), atThreshold]
  have c5 := branch_closed (input := input) (out := out) (boundary.rebase frame.stable) valid
    (frame.image_preserved boundary loaded) even pc value vq tq
  have c6 := continue_byte_closed (input := input) (out := out) (boundary.rebase first.2.stable) valid
    (first.2.image_preserved boundary loaded) even pc6 value v6
  have c7 := store_continued_closed (input := input) (out := out) (boundary.rebase f6.stable) valid
    (f6.image_preserved boundary loaded) even pc7 cursor7 x10 inside slot
  have c5' : ClosedReplay base (PeerSafe p base input out) t [siteAt 5] one := by
    simpa [notLast, one, advanceOnly] using c5
  exact ⟨c5'.trans (c6.trans c7), f7, pc8, v8, cursor8, thresh8⟩

theorem Frame.continued_suffix_closed {p : Placement} {s t : Machine} {base cursor value input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 8))
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) :
    let one := writeAdvanced base 8 t .x13 (cursor + 1#64)
    let two := writeAdvanced base 9 one .x12 (value >>> 7)
    let three := jumpState base two
    ClosedReplay base (PeerSafe p base input out) t [siteAt 8, siteAt 9, siteAt 10] three ∧ Frame p output s three ∧
      three.regs.get? .PC = some (sitePC base 5) ∧ three.regs.get? .x12 = some (value >>> 7) ∧
      three.regs.get? .x13 = some (cursor + 1#64) ∧ three.regs.get? .x14 = some 128#64 ∧
      three.mem = t.mem := by
  dsimp only
  let one := writeAdvanced base 8 t .x13 (cursor + 1#64)
  let two := writeAdvanced base 9 one .x12 (value >>> 7)
  let three := jumpState base two
  have cursorQ : (Libp2p.VarintPut.RISCV64.prepared base 8 t).regs.get? .x13 = some cursor := by
    rw [prepared_read_other _ _ _ _ (by decide), atCursor]
  obtain ⟨r8, f8⟩ := frame.increment_continued boundary valid loaded even pc cursor cursorQ
  have pc9 : one.regs.get? .PC = some (sitePC base 9) := by
    have h := writeAdvanced_pc base 8 t .x13 (cursor + 1#64)
    simpa [one, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have valueQ : (Libp2p.VarintPut.RISCV64.prepared base 9 one).regs.get? .x12 = some value := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), atValue]
  obtain ⟨r9, f9⟩ := f8.shift boundary valid loaded even pc9 value valueQ
  have pc10 : two.regs.get? .PC = some (sitePC base 10) := by
    have h := writeAdvanced_pc base 9 one .x12 (value >>> 7)
    simpa [two, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  obtain ⟨r10, f10⟩ := f9.loop_jump boundary valid loaded even pc10
  have pc5 : three.regs.get? .PC = some (sitePC base 5) := jumpState_pc _ _
  have value5 : three.regs.get? .x12 = some (value >>> 7) := by
    rw [jumpState_read _ _ _ (by decide) (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have cursor5 : three.regs.get? .x13 = some (cursor + 1#64) := by
    rw [jumpState_read _ _ _ (by decide) (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have threshold5 : three.regs.get? .x14 = some 128#64 := by
    rw [jumpState_read _ _ _ (by decide) (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), atThreshold]
  have c8 := increment_continued_closed (input := input) (out := out) (boundary.rebase frame.stable) valid
    (frame.image_preserved boundary loaded) even pc cursor cursorQ
  have c9 := shift_closed (input := input) (out := out) (boundary.rebase f8.stable) valid
    (f8.image_preserved boundary loaded) even pc9 value valueQ
  have c10 := jump_closed (input := input) (out := out) (boundary.rebase f9.stable) valid
    (f9.image_preserved boundary loaded) even pc10
  exact ⟨c8.trans (c9.trans c10), f10, pc5, value5, cursor5, threshold5, rfl⟩

theorem Frame.continued_iteration_closed {p : Placement} {s t : Machine} {base cursor value input out : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (more : 128 ≤ value.toNat)
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) (inside : output.Contains cursor)
    (slot : ∃ i, i < 24 ∧ cursor = out + BitVec.ofNat 64 i) :
    ∃ final, ClosedReplay base (PeerSafe p base input out) t [siteAt 5, siteAt 6, siteAt 7, siteAt 8, siteAt 9, siteAt 10] final ∧
      Frame p output s final ∧ final.regs.get? .PC = some (sitePC base 5) ∧
      final.regs.get? .x12 = some (value >>> 7) ∧ final.regs.get? .x13 = some (cursor + 1#64) ∧
      final.regs.get? .x14 = some 128#64 ∧
      final.mem = (patchByte t (p.physical cursor) ((value ||| 128#64).truncate 8)).mem := by
  let one := advanceOnly base 5 t
  let two := writeAdvanced base 6 one .x10 (value ||| 128#64)
  let three := byteState base 7 two (p.physical cursor) ((value ||| 128#64).truncate 8)
  obtain ⟨r1, f1, pc1, v1, c1, t1⟩ := frame.continued_store_prefix_closed (input := input) (out := out) boundary valid loaded even pc more
    atValue atCursor atThreshold inside slot
  obtain ⟨r2, f2, pc2, v2, c2, t2, mem2⟩ := f1.continued_suffix_closed (input := input) (out := out) boundary valid loaded even pc1 v1 c1 t1
  refine ⟨_, r1.trans r2, f2, pc2, v2, c2, t2, ?_⟩
  exact mem2

end Libp2p.VarintPut.RISCV64
