import Proofs.VarintPutRISCV64Concurrency
import Proofs.VarintPutRISCV64Output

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

theorem Frame.terminal_store_prefix_closed {p : Placement} {s t : Machine} {base input out cursor value : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (last : value.toNat < 128)
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) (inside : output.Contains cursor)
    (slot : ∃ i, i < 24 ∧ cursor = out + BitVec.ofNat 64 i) :
    let one := takenState base t
    let two := byteState base 11 one (p.physical cursor) (value.truncate 8)
    ClosedReplay base (PeerSafe p base input out) t [siteAt 5, siteAt 11] two ∧ Frame p output s two ∧
      two.regs.get? .PC = some (sitePC base 12) ∧ two.regs.get? .x13 = some cursor ∧
      two.mem = (patchByte t (p.physical cursor) (value.truncate 8)).mem := by
  dsimp only
  let one := takenState base t
  let two := byteState base 11 one (p.physical cursor) (value.truncate 8)
  have vq : (Libp2p.VarintPut.RISCV64.prepared base 5 t).regs.get? .x12 = some value := by
    rw [prepared_read_other _ _ _ _ (by decide), atValue]
  have tq : (Libp2p.VarintPut.RISCV64.prepared base 5 t).regs.get? .x14 = some 128#64 := by
    rw [prepared_read_other _ _ _ _ (by decide), atThreshold]
  have branch := frame.branch boundary valid loaded even pc value vq tq
  have first : Replay base t [siteAt 5] one ∧ Frame p output s one := by
    simpa [last, one, takenState] using branch
  have pc11 : one.regs.get? .PC = some (sitePC base 11) := takenState_pc _ _
  have cursor11 : (Libp2p.VarintPut.RISCV64.prepared base 11 one).regs.get? .x13 = some cursor := by
    rw [prepared_read_other _ _ _ _ (by decide), takenState_read _ _ _ (by decide) (by decide), atCursor]
  have v11 : (Libp2p.VarintPut.RISCV64.prepared base 11 one).regs.get? .x12 = some value := by
    rw [prepared_read_other _ _ _ _ (by decide), takenState_read _ _ _ (by decide) (by decide), atValue]
  obtain ⟨r11, f11⟩ := first.2.store_terminal boundary valid loaded even pc11 cursor11 (read_x12 _ _ v11) inside
  have pc12 : two.regs.get? .PC = some (sitePC base 12) := by
    have h := byteState_pc base 11 one (p.physical cursor) (value.truncate 8)
    simpa [two, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have cursor12 : two.regs.get? .x13 = some cursor := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide), takenState_read _ _ _ (by decide) (by decide), atCursor]
  have c5 := branch_closed (input := input) (out := out) (boundary.rebase frame.stable) valid
    (frame.image_preserved boundary loaded) even pc value vq tq
  have c5' : ClosedReplay base (PeerSafe p base input out) t [siteAt 5] one := by
    simpa [last, one, takenState] using c5
  have c11 := store_terminal_closed (input := input) (out := out) (boundary.rebase first.2.stable) valid
    (first.2.image_preserved boundary loaded) even pc11 cursor11 v11 inside slot
  exact ⟨c5'.trans c11, f11, pc12, cursor12, rfl⟩

theorem Frame.terminal_suffix_closed {p : Placement} {s t : Machine} {base input cursor out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 12)) (atCursor : t.regs.get? .x13 = some cursor)
    (atOut : t.regs.get? .x11 = some out) (atLink : t.regs.get? .x1 = some target)
    (inside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1) :
    ∃ final, ClosedReplay base (PeerSafe p base input out) t [siteAt 12, siteAt 13, siteAt 14, siteAt 15, siteAt 16, siteAt 17] final ∧
      Frame p output s final ∧ final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (Libp2p.VarintPut.RISCV64.patchWord t (p.physical out) (cursor + 1#64 - out - 8#64)).mem := by
  let length := cursor + 1#64 - out - 8#64
  let one := writeAdvanced base 12 t .x13 (cursor + 1#64)
  let two := writeAdvanced base 13 one .x13 (cursor + 1#64 - out)
  let three := writeAdvanced base 14 two .x13 length
  let four := wordState base 15 three (p.physical out) length
  let five := writeAdvanced base 16 four .x10 0#64
  let six := returnState base five target
  have c12 : (Libp2p.VarintPut.RISCV64.prepared base 12 t).regs.get? .x13 = some cursor := by
    rw [prepared_read_other _ _ _ _ (by decide), atCursor]
  obtain ⟨r12, f12⟩ := frame.increment_terminal boundary valid loaded even pc cursor c12
  have pc13 : one.regs.get? .PC = some (sitePC base 13) := by
    have h := writeAdvanced_pc base 12 t .x13 (cursor + 1#64)
    simpa [one, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have c13 : (Libp2p.VarintPut.RISCV64.prepared base 13 one).regs.get? .x13 = some (cursor + 1#64) := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have o13 : (Libp2p.VarintPut.RISCV64.prepared base 13 one).regs.get? .x11 = some out := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), atOut]
  obtain ⟨r13, f13⟩ := f12.subtract boundary valid loaded even pc13 (cursor + 1#64) out c13 o13
  have pc14 : two.regs.get? .PC = some (sitePC base 14) := by
    have h := writeAdvanced_pc base 13 one .x13 (cursor + 1#64 - out)
    simpa [two, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have c14 : (Libp2p.VarintPut.RISCV64.prepared base 14 two).regs.get? .x13 = some (cursor + 1#64 - out) := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  obtain ⟨r14, f14⟩ := f13.subtract_prefix boundary valid loaded even pc14 (cursor + 1#64 - out) c14
  have pc15 : three.regs.get? .PC = some (sitePC base 15) := by
    have h := writeAdvanced_pc base 14 two .x13 length
    simpa [three, length, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have o15 : (Libp2p.VarintPut.RISCV64.prepared base 15 three).regs.get? .x11 = some out := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), atOut]
  have c15 : (Libp2p.VarintPut.RISCV64.prepared base 15 three).regs.get? .x13 = some length := by
    rw [prepared_read_other _ _ _ _ (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  obtain ⟨r15, f15⟩ := f14.store_length boundary valid loaded even pc15 o15 c15 inside alignedOut
  have pc16 : four.regs.get? .PC = some (sitePC base 16) := by
    have h := wordState_pc base 15 three (p.physical out) length
    simpa [four, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  obtain ⟨r16, f16⟩ := f15.zero boundary valid loaded even pc16
  have pc17 : five.regs.get? .PC = some (sitePC base 17) := by
    have h := writeAdvanced_pc base 16 four .x10 0#64
    simpa [five, sequentialTarget, sitePC, siteAt, sites, Encoding.width, BitVec.add_assoc] using h
  have link17 : five.regs.get? .x1 = some target := by
    rw [writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), wordState_read _ _ _ _ _ _ (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      writeAdvanced_read_other _ _ _ _ _ _ (by decide) (by decide) (by decide), atLink]
  obtain ⟨r17, f17⟩ := f16.return_ boundary valid loaded even target pc17 link17 alignedReturn
  have status : six.regs.get? .x10 = some 0#64 := by
    rw [returnState_read _ _ _ _ (by decide) (by decide), writeAdvanced_read_same _ _ _ _ _ (by decide)]
  have s12 := increment_terminal_closed (input := input) (out := out) (boundary.rebase frame.stable) valid
    (frame.image_preserved boundary loaded) even pc cursor c12
  have s13 := subtract_closed (input := input) (out := out) (boundary.rebase f12.stable) valid
    (f12.image_preserved boundary loaded) even pc13 (cursor + 1#64) out c13 o13
  have s14 := subtract_prefix_closed (input := input) (out := out) (boundary.rebase f13.stable) valid
    (f13.image_preserved boundary loaded) even pc14 (cursor + 1#64 - out) c14
  have s15 := store_length_closed (input := input) (boundary.rebase f14.stable) valid
    (f14.image_preserved boundary loaded) even pc15 o15 c15 inside alignedOut
  have s16 := zero_closed (input := input) (out := out) (boundary.rebase f15.stable) valid
    (f15.image_preserved boundary loaded) even pc16
  have s17 := return_closed (input := input) (out := out) (boundary.rebase f16.stable) valid
    (f16.image_preserved boundary loaded) even pc17 link17 alignedReturn
  exact ⟨six, s12.trans (s13.trans (s14.trans (s15.trans (s16.trans s17)))), f17,
    returnState_pc _ _ _, status, rfl⟩

theorem Frame.terminal_iteration_closed {p : Placement} {s t : Machine} {base input cursor out value target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5)) (last : value.toNat < 128)
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) (atOut : t.regs.get? .x11 = some out)
    (atLink : t.regs.get? .x1 = some target) (byteInside : output.Contains cursor)
    (slot : ∃ i, i < 24 ∧ cursor = out + BitVec.ofNat 64 i)
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1) :
    ∃ final, ClosedReplay base (PeerSafe p base input out) t [siteAt 5, siteAt 11, siteAt 12, siteAt 13, siteAt 14, siteAt 15, siteAt 16, siteAt 17] final ∧
      Frame p output s final ∧ final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (Libp2p.VarintPut.RISCV64.patchWord (patchByte t (p.physical cursor) (value.truncate 8))
        (p.physical out) (cursor + 1#64 - out - 8#64)).mem := by
  let one := takenState base t
  let two := byteState base 11 one (p.physical cursor) (value.truncate 8)
  obtain ⟨r1, f1, pc1, c1, mem1⟩ := frame.terminal_store_prefix_closed (input := input) (out := out) boundary valid loaded even pc last
    atValue atCursor atThreshold byteInside slot
  have out2 : two.regs.get? .x11 = some out := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide), takenState_read _ _ _ (by decide) (by decide), atOut]
  have link2 : two.regs.get? .x1 = some target := by
    rw [byteState_read _ _ _ _ _ _ (by decide) (by decide), takenState_read _ _ _ (by decide) (by decide), atLink]
  obtain ⟨final, r2, f2, pc2, status, mem2⟩ :=
    f1.terminal_suffix_closed (input := input) boundary valid loaded even pc1 c1 out2 link2 lengthInside alignedOut alignedReturn
  refine ⟨final, r1.trans r2, f2, pc2, status, ?_⟩
  rw [mem2]
  exact patchWord_mem_congr _ _ _ _ mem1

def terminalTrace : List Site := [siteAt 5, siteAt 11, siteAt 12, siteAt 13, siteAt 14, siteAt 15, siteAt 16, siteAt 17]
def continuedTrace : List Site := [siteAt 5, siteAt 6, siteAt 7, siteAt 8, siteAt 9, siteAt 10]

/-- The writer's fetched path depends on the public integer. -/
def loopTrace (fuel : Nat) (value : BitVec 64) : List Site :=
  match fuel with
  | 0 => terminalTrace
  | fuel + 1 =>
    if value.toNat < 128 then terminalTrace
    else continuedTrace ++ loopTrace fuel (value >>> 7)

def callTrace (value : BitVec 64) : List Site :=
  [siteAt 0, siteAt 1, siteAt 2, siteAt 3, siteAt 4] ++ loopTrace 9 value

theorem Frame.loop_closed (fuel : Nat) {p : Placement} {s t : Machine} {base input cursor out value target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (frame : Frame p output s t) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base 5))
    (atValue : t.regs.get? .x12 = some value) (atCursor : t.regs.get? .x13 = some cursor)
    (atThreshold : t.regs.get? .x14 = some 128#64) (atOut : t.regs.get? .x11 = some out)
    (atLink : t.regs.get? .x1 = some target)
    (enough : (value >>> (7 * fuel)).toNat < 128)
    (bytesInside : ∀ i, i ≤ fuel → output.Contains (cursor + BitVec.ofNat 64 i))
    (slots : ∀ i, i ≤ fuel → ∃ j, j < 24 ∧ cursor + BitVec.ofNat 64 i = out + BitVec.ofNat 64 j)
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1) :
    let bytes := Libp2p.VarintPut.machineBytes (fuel + 1) value
    let trace := loopTrace fuel value
    ∃ final, trace.length ≤ 6 * fuel + 8 ∧ ClosedReplay base (PeerSafe p base input out) t trace final ∧
      Frame p output s final ∧ final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (Libp2p.VarintPut.RISCV64.patchWord (patchBytes p t cursor bytes) (p.physical out)
        (cursor + BitVec.ofNat 64 bytes.length - out - 8#64)).mem := by
  induction fuel generalizing t cursor value with
  | zero =>
    have last : value.toNat < 128 := by simpa using enough
    have inside : output.Contains cursor := by simpa using bytesInside 0 (by omega)
    obtain ⟨final, run, framed, ret, status, mem⟩ := frame.terminal_iteration_closed (input := input) boundary valid loaded even pc last
      atValue atCursor atThreshold atOut atLink inside (by simpa using slots 0 (by omega)) lengthInside alignedOut alignedReturn
    refine ⟨final, by simp [loopTrace, terminalTrace, last], by simpa [loopTrace, terminalTrace, last] using run, framed, ret, status, ?_⟩
    simpa [Libp2p.VarintPut.machineBytes, last, patchBytes] using mem
  | succ fuel ih =>
    by_cases last : value.toNat < 128
    · have inside : output.Contains cursor := by simpa using bytesInside 0 (by omega)
      obtain ⟨final, run, framed, ret, status, mem⟩ := frame.terminal_iteration_closed (input := input) boundary valid loaded even pc last
        atValue atCursor atThreshold atOut atLink inside (by simpa using slots 0 (by omega)) lengthInside alignedOut alignedReturn
      refine ⟨final, by simp [loopTrace, terminalTrace, last], by simpa [loopTrace, terminalTrace, last] using run, framed, ret, status, ?_⟩
      simpa [Libp2p.VarintPut.machineBytes, last, patchBytes] using mem
    · have more : 128 ≤ value.toNat := by omega
      have inside : output.Contains cursor := by simpa using bytesInside 0 (by omega)
      obtain ⟨mid, first, framed, pc', value', cursor', threshold', mem⟩ :=
        frame.continued_iteration_closed (input := input) (out := out) boundary valid loaded even pc more
          atValue atCursor atThreshold inside (by simpa using slots 0 (by omega))
      have out' : mid.regs.get? .x11 = some out := by
        rw [framed.stable.1.registers .x11 rfl, ← frame.stable.1.registers .x11 rfl, atOut]
      have link' : mid.regs.get? .x1 = some target := by
        rw [framed.stable.1.registers .x1 rfl, ← frame.stable.1.registers .x1 rfl, atLink]
      have enough' : ((value >>> 7) >>> (7 * fuel)).toNat < 128 := by
        rw [← BitVec.shiftRight_add]
        simpa [Nat.mul_succ, Nat.add_comm] using enough
      have inside' : ∀ i, i ≤ fuel → output.Contains (cursor + 1#64 + BitVec.ofNat 64 i) := by
        intro i hi
        have h := bytesInside (i + 1) (by omega)
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        simpa [Nat.add_comm] using h
      have slots' : ∀ i, i ≤ fuel → ∃ j, j < 24 ∧
          cursor + 1#64 + BitVec.ofNat 64 i = out + BitVec.ofNat 64 j := by
        intro i hi
        have h := slots (i + 1) (by omega)
        rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        simpa [Nat.add_comm] using h
      obtain ⟨final, bound, rest, framed', ret, status, result⟩ :=
        ih framed pc' value' cursor' threshold' out' link' enough' inside' slots'
      have path : loopTrace (fuel + 1) value = continuedTrace ++ loopTrace fuel (value >>> 7) := by
        simp [loopTrace, last]
      refine ⟨final, by rw [path]; simp [continuedTrace]; omega, ?_, framed', ret, status, ?_⟩
      · rw [path]
        exact first.trans rest
      rw [result]
      have bytesEq : Libp2p.VarintPut.machineBytes (fuel + 1 + 1) value =
          ((value ||| 128#64).truncate 8) :: Libp2p.VarintPut.machineBytes (fuel + 1) (value >>> 7) := by
        simp only [Libp2p.VarintPut.machineBytes, last, if_false]
        rfl
      rw [bytesEq]
      simp only [List.length_cons, patchBytes]
      have count (n : Nat) : cursor + BitVec.ofNat 64 (n + 1) = cursor + 1#64 + BitVec.ofNat 64 n := by
        simp only [BitVec.ofNat_add]
        rw [BitVec.add_comm (BitVec.ofNat 64 n), ← BitVec.add_assoc]
      rw [count (Libp2p.VarintPut.machineBytes (fuel + 1) (value >>> 7)).length]
      simpa only [BitVec.add_zero] using patchOutput_mem_congr p mid (patchByte t (p.physical cursor) ((value ||| 128#64).truncate 8))
        (cursor + 1#64) out
        (cursor + 1#64 + BitVec.ofNat 64 (Libp2p.VarintPut.machineBytes (fuel + 1) (value >>> 7)).length - out - 8#64)
        (Libp2p.VarintPut.machineBytes (fuel + 1) (value >>> 7)) mem

private theorem encoded_length_address (output length : BitVec 64) :
    output + 8#64 + length - output - 8#64 = length := by
  rw [BitVec.sub_sub, BitVec.add_comm (output + 8#64) length, BitVec.add_sub_cancel]

set_option maxHeartbeats 4000000 in
/-- Full fetched RISC-V invocation refines the pinned EthLib encoding. -/
theorem actual_execution_reference_closed {p : Placement} {s : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (link : s.regs.get? .x1 = some target) (readable : ∃ r ∈ inputs, Span r input 8)
    (inAligned : input.toNat % 8 = 0) (first : Span output (out + 8#64) 8)
    (firstAligned : (out + 8#64).toNat % 8 = 0) (second : Span output (out + 16#64) 8)
    (secondAligned : (out + 16#64).toNat % 8 = 0)
    (byteInside : ∀ i, i ≤ 9 → output.Contains (out + 8#64 + BitVec.ofNat 64 i))
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1) :
    let value := UInt64.ofBitVec (mappedBytes (p.view s) input 8)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0
    let trace := callTrace (mappedBytes (p.view s) input 8)
    ∃ final, trace.length ≤ 67 ∧ ClosedReplay base (PeerSafe p base input out) s trace final ∧ Frame p output s final ∧
      final.regs.get? .PC = some target ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord (patchBytes p cleared (out + 8#64) bytes) (p.physical out)
        (BitVec.ofNat 64 bytes.length)).mem := by
  let v := mappedBytes (p.view (prepared base 0 s)) input 8
  let one := writeAdvanced base 0 s .x12 v
  let two := clearState base 1 one (p.physical (out + 8#64))
  let three := clearState base 2 two (p.physical (out + 16#64))
  let four := writeAdvanced base 3 three .x13 (out + 8#64)
  let five := writeAdvanced base 4 four .x14 128#64
  let cleared := patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0
  obtain ⟨setup, framed, atPC, atValue, atCursor, atThreshold, atOut⟩ :=
    Frame.setup_closed boundary valid loaded even pc inPtr outPtr readable inAligned first firstAligned second secondAligned
  have atLink : five.regs.get? .x1 = some target := by
    rw [framed.stable.1.registers .x1 rfl, link]
  have enough : (v >>> (7 * 9)).toNat < 128 := Libp2p.VarintPut.terminal_after_nine_shifts v
  obtain ⟨final, bound, rest, frame', ret, status, result⟩ :=
    framed.loop_closed 9 (input := input) boundary valid loaded even atPC atValue atCursor atThreshold atOut atLink enough
      byteInside (by
        intro i hi
        refine ⟨8 + i, by omega, ?_⟩
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]) lengthInside alignedOut alignedReturn
  have sameValue : v = mappedBytes (p.view s) input 8 := by
    rfl
  refine ⟨final, by simp [callTrace]; rw [← sameValue]; omega, setup.trans rest, frame', ret, status, ?_⟩
  rw [result]
  have bytes : Libp2p.VarintPut.machineBytes 10 v =
      (Libp2p.VarintPut.reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8))).map UInt8.toBitVec := by
    simpa [v, prepared, put, Placement.view] using Libp2p.VarintPut.machineBytes_eq_reference (UInt64.ofBitVec v)
  rw [bytes, encoded_length_address]
  apply patchOutput_mem_congr
  rfl

theorem ClosedReplay.replay {base : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Site} (run : ClosedReplay base safe s events t) : Replay base s events t := by
  induction run with
  | done _ => exact .done _
  | next step _ ih => exact (step [] (by simp)).trans ih

/-- Peer byte stores and CPU retirements can occur only before the first return PC. -/
inductive ScheduledFirstReturn (base stop : Address) (safe : Address → Prop) :
    Machine → List Site → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some stop) :
      ScheduledFirstReturn base stop safe s [] s
  | cpu {s t u : Machine} {event : Site} {events : List Site}
      (beforeReturn : s.regs.get? .PC ≠ some stop)
      (step : Replay base s [event] t)
      (rest : ScheduledFirstReturn base stop safe t events u) :
      ScheduledFirstReturn base stop safe s (event :: events) u
  | peer {s t : Machine} {events : List Site} (a : Address) (b : BitVec 8)
      (beforeReturn : s.regs.get? .PC ≠ some stop) (allowed : safe a)
      (rest : ScheduledFirstReturn base stop safe (patchByte s a b) events t) :
      ScheduledFirstReturn base stop safe s events t

theorem ScheduledFirstReturn.peers_before {base stop : Address} {safe : Address → Prop}
    {s t : Machine} {events : List Site} (writes : List (Address × BitVec 8))
    (beforeReturn : s.regs.get? .PC ≠ some stop)
    (allowed : ∀ w ∈ writes, safe w.1)
    (run : ScheduledFirstReturn base stop safe (applyPeerWrites s writes) events t) :
    ScheduledFirstReturn base stop safe s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w rest ih =>
    apply ScheduledFirstReturn.peer w.1 w.2 beforeReturn (allowed w (by simp))
    exact ih beforeReturn (by intro v member; exact allowed v (by simp [member])) run

/-- Every finite sequence of permitted stores before each instruction preserves first return. -/
theorem ClosedReplay.schedule_first_return {base stop : Address} {safe : Address → Prop}
    {s t : Machine} {events : List Site} (run : ClosedReplay base safe s events t)
    (returned : t.regs.get? .PC = some stop)
    (outside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (slots : List (List (Address × BitVec 8))) (size : slots.length = events.length)
    (allowed : ∀ w ∈ slots.flatten, safe w.1) :
    ScheduledFirstReturn base stop safe s events (applyPeerWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state =>
      cases slots with
      | nil => exact .done _ returned
      | cons _ _ => simp at size
  | cons event events ih =>
    cases run with
    | next step rest =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = events.length := by simpa using size
        have firstAllowed : ∀ w ∈ first, safe w.1 := by intro w member; apply allowed w; simp [member]
        have laterAllowed : ∀ w ∈ later.flatten, safe w.1 := by intro w member; apply allowed w; simp [member]
        have beforeReturn : s.regs.get? .PC ≠ some stop := by
          cases step [] (by simp) with
          | next site member atPC _ _ _ _ =>
            change s.regs.get? .PC = _ at atPC
            rw [atPC]
            intro hit
            exact outside event member (Option.some.inj hit)
        have prefixed := rest.prefix first firstAllowed
        have scheduled := ih prefixed (by simpa [applyPeerWrites_regs] using returned) later laterSize laterAllowed
        have one := ScheduledFirstReturn.cpu (by simpa [applyPeerWrites_regs] using beforeReturn)
          (step first firstAllowed) scheduled
        simpa only [List.flatten_cons, applyPeerWrites_append] using
          (ScheduledFirstReturn.peers_before first beforeReturn firstAllowed one)

theorem peer_output_unchanged {p : Placement} {s : Machine} {base input out : Address}
    (writes : List (Address × BitVec 8)) (allowed : ∀ w ∈ writes, PeerSafe p base input out w.1)
    (i : Nat) (hi : i < 24) :
    (p.view (applyPeerWrites s writes)).byteAt (out + BitVec.ofNat 64 i) =
      (p.view s).byteAt (out + BitVec.ofNat 64 i) := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    have apart := (allowed w (by simp)).2.2.2 i hi
    change (p.view (applyPeerWrites (patchByte s w.1 w.2) rest)).byteAt _ = _
    rw [ih (by intro v mem; exact allowed v (by simp [mem]))]
    exact view_patch_peer _ _ _ _ _ apart.symm

theorem actual_scheduled_fixed_output {p : Placement} {s : Machine} {base input out target : Address}
    {inputs : List Region} {output : Region} (boundary : Boundary p s base inputs output)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (inPtr : s.regs.get? .x10 = some input) (outPtr : s.regs.get? .x11 = some out)
    (link : s.regs.get? .x1 = some target) (readable : ∃ r ∈ inputs, Span r input 8)
    (inAligned : input.toNat % 8 = 0) (first : Span output (out + 8#64) 8)
    (firstAligned : (out + 8#64).toNat % 8 = 0) (second : Span output (out + 16#64) 8)
    (secondAligned : (out + 16#64).toNat % 8 = 0)
    (byteInside : ∀ i, i ≤ 9 → output.Contains (out + 8#64 + BitVec.ofNat 64 i))
    (lengthInside : Span output out 8) (alignedOut : out.toNat % 8 = 0)
    (alignedReturn : Sail.BitVec.access target 0 = 0#1)
    (returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target) :
    let value := UInt64.ofBitVec (mappedBytes (p.view s) input 8)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let trace := callTrace (mappedBytes (p.view s) input 8)
    ∃ final, trace.length ≤ 67 ∧ FirstReturn base target s trace final ∧
      Frame p output s final ∧
      ∀ slots : List (List (Address × BitVec 8)), slots.length = trace.length →
        (∀ w ∈ slots.flatten, PeerSafe p base input out w.1) →
        let scheduled := applyPeerWrites final slots.flatten
        ScheduledFirstReturn base target (PeerSafe p base input out) s trace scheduled ∧
        scheduled.regs.get? .PC = some target ∧ scheduled.regs.get? .x10 = some 0#64 ∧
        (∀ i, (inside : i < bytes.length) →
          (p.view scheduled).byteAt (out + 8#64 + BitVec.ofNat 64 i) = bytes[i]) ∧
        (∀ j, j < 8 → (p.view scheduled).byteAt (out + BitVec.ofNat 64 j) =
          ((BitVec.ofNat 64 bytes.length) >>> (8 * j)).setWidth 8) ∧
        ∀ i, bytes.length ≤ i → i < 16 →
          (p.view scheduled).byteAt (out + 8#64 + BitVec.ofNat 64 i) = 0 := by
  dsimp only
  let value := UInt64.ofBitVec (mappedBytes (p.view s) input 8)
  let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
  let cleared := patchWord (patchWord s (p.physical (out + 8#64)) 0) (p.physical (out + 16#64)) 0
  obtain ⟨final, bound, run, frame, ret, status, mem⟩ :=
    actual_execution_reference_closed boundary valid loaded even pc inPtr outPtr link readable inAligned
      first firstAligned second secondAligned byteInside lengthInside alignedOut alignedReturn
  refine ⟨final, bound, run.replay.toFirstReturn ret returnOutside, frame, ?_⟩
  intro slots size allowed
  have byteBound : bytes.length ≤ 10 := by
    simpa [bytes] using Libp2p.VarintPut.reference_length_le value
  have payload i (hi : i < 16) :
      (p.view (applyPeerWrites final slots.flatten)).byteAt (out + 8#64 + BitVec.ofNat 64 i) =
        (p.view final).byteAt (out + 8#64 + BitVec.ofNat 64 i) := by
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using
      peer_output_unchanged (s := final) slots.flatten allowed (8 + i) (by omega)
  refine ⟨run.schedule_first_return ret returnOutside slots size allowed,
    by simpa [applyPeerWrites_regs] using ret, by simpa [applyPeerWrites_regs] using status, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < bytes.length := hi
    rw [payload i (by omega)]
    have observed := patchOutput_view_index p cleared (out + 8#64) out bytes i hi'
      (fun j k hj hk hne => boundary.encoder_bytes_injective byteInside j k (by omega) (by omega) hne)
      (boundary.encoder_word_apart byteInside lengthInside i (by omega))
    unfold Placement.view at observed ⊢
    simp only at observed ⊢
    rw [mem]
    exact observed
  · intro j hj
    rw [peer_output_unchanged (s := final) slots.flatten allowed j (by omega)]
    have observed := patchWord_view_index p (patchBytes p cleared (out + 8#64) bytes)
      (p.physical out) (BitVec.ofNat 64 bytes.length) (out + BitVec.ofNat 64 j) j hj
      (boundary.contiguousWord out lengthInside j hj)
    unfold Placement.view at observed ⊢
    simp only at observed ⊢
    rw [mem]
    exact observed
  · intro i past hi
    rw [payload i hi]
    have observed := boundary.encoder_tail_zero first second lengthInside bytes i past hi
    unfold Placement.view at observed ⊢
    simp only at observed ⊢
    rw [mem]
    exact observed

end Libp2p.VarintPut.RISCV64
