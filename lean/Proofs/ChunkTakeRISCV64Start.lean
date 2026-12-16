import Proofs.ChunkTakeRISCV64Held
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem probe (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c) u ∧
      Probe c p s u (if remaining c.q < c.q.limit then 10 else 9) := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-16#12) input
  have adjust : c.stack + (-16#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have sp1 : m1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have val1 : m1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let m2 := storeAdvanced p c.base 1 m1 c.frame c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frame) (a := c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl rfl) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have sp2 : m2.regs.get? .x2 = some c.frame :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp1


  have val2 : m2.regs.get? .x11 = some c.input :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.inputPtr)

  have st2 : m2.regs.get? .x10 = some c.state :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.statePtr)
  have dst2 : m2.regs.get? .x12 = some c.output :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.destPtr)
  have heap := (requestWord e ((spillDelta e).widen workOwned) (.inl rfl)).trans e.inputs.heap.1
  have len := (workWord e (spillDelta e) (.inr (chunkCell e.valid _ 8 (by decide) (by decide)))).trans e.inputs.length
  have sent := (workWord e (spillDelta e) (.inr (chunkCell e.valid _ 16 (by decide) (by decide)))).trans e.inputs.sent
  have lim := (workWord e (spillDelta e) (.inl rfl)).trans e.inputs.limit
  have p2 : m2.regs.get? .x11 = some (c.input) := val2
  have ok2 : c.readable (c.input) 8 := ⟨rfl,(.inl rfl)⟩
  let m3 := advanceRegister c.base 2 m2 .x13 (c.q.heap.offset)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.input) (a:=c.input) (word:=c.q.heap.offset) e
    (.Regidx 11) (.Regidx 13) 0 .x13 id rfl ok2 (alignRead e ok2) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans p2)) heap put13 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.input,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map (fun x => (x + (0#64),8))) = _
    rw [p2]; simp only [Option.map_some,BitVec.add_zero]
  have v3 : m3.regs.get? .x13 = some (c.q.heap.offset) := advance_known _ _ _ _ _ (by decide)
  have base3 : m3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m3,go_other,proceeded,redirected,advance_other,store_other,advance_known,st2]
  have add3 := Observed.RISCV64.execute_add (prepared c.base 3 m3) _
    (.Regidx 13) (.Regidx 10) (.Regidx 14) (c.state) (c.q.heap.offset)
    (reg10 _ _ ((prepare_read (by decide)).trans base3))
    (reg13 _ _ ((prepare_read (by decide)).trans v3)) (put14 _ _)
  let m4 := advanceRegister c.base 3 m3 .x14 (chunk c.state c.q)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x14 (chunk c.state c.q) rfl (by decide) rfl add3
  have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
  have p4 : m4.regs.get? .x14 = some (chunk c.state c.q) := advance_known _ _ _ _ _ (by decide)
  have ok4 : c.readable (chunk c.state c.q+8) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (chunkCell e.valid _ 8 (by decide) (by decide))))))⟩
  let m5 := advanceRegister c.base 4 m4 .x15 (c.q.length)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=chunk c.state c.q) (a:=chunk c.state c.q+8) (word:=c.q.length) e
    (.Regidx 14) (.Regidx 15) 8 .x15 id rfl ok4 (alignRead e ok4) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p4)) len put15 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (chunk c.state c.q+8,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x14).map (fun x => (x + (8#64),8))) = _
    rw [p4]; rfl
  have p5 : m5.regs.get? .x14 = some (chunk c.state c.q) := by
    simp (disch := decide) only [m5,m4,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have ok5 : c.readable (chunk c.state c.q+16) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (chunkCell e.valid _ 16 (by decide) (by decide))))))⟩
  let m6 := advanceRegister c.base 5 m5 .x16 (c.q.sent)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=chunk c.state c.q) (a:=chunk c.state c.q+16) (word:=c.q.sent) e
    (.Regidx 14) (.Regidx 16) 16 .x16 id rfl ok5 (alignRead e ok5) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p5)) sent put16 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (chunk c.state c.q+16,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x14).map (fun x => (x + (16#64),8))) = _
    rw [p5]; rfl
  have len6 : m6.regs.get? .x15 = some (c.q.length) := by
    simp (disch := decide) only [m6,m5,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have v6 : m6.regs.get? .x16 = some (c.q.sent) := advance_known _ _ _ _ _ (by decide)
  have add6 := Observed.RISCV64.execute_sub (prepared c.base 6 m6) _
    (.Regidx 16) (.Regidx 15) (.Regidx 17) (c.q.length) (c.q.sent)
    (reg15 _ _ ((prepare_read (by decide)).trans len6))
    (reg16 _ _ ((prepare_read (by decide)).trans v6)) (put17 _ _)
  let m7 := advanceRegister c.base 6 m6 .x17 (remaining c.q)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x17 (remaining c.q) rfl (by decide) rfl add6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have p7 : m7.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,go_other,proceeded,redirected,advance_other,store_other,advance_known,val2]
  have ok7 : c.readable (c.input+8) 8 := ⟨rfl,(.inr (.inl (.inr (.inl rfl))))⟩
  let m8 := advanceRegister c.base 7 m7 .x5 (c.q.limit)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.input) (a:=c.input+8) (word:=c.q.limit) e
    (.Regidx 11) (.Regidx 5) 8 .x5 id rfl ok7 (alignRead e ok7) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p7)) lim put5 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.input+8,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [p7]; rfl
  have left8 : m8.regs.get? .x17 = some (remaining c.q) := by
    simp (disch := decide) only [m8,m7,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have v8 : m8.regs.get? .x5 = some (c.q.limit) := advance_known _ _ _ _ _ (by decide)
  let m9 := go c.base 8 10 m8 (remaining c.q < c.q.limit)
  obtain ⟨h8,l9⟩ := l8.choose (j:=10) (k:=9) e rfl (remaining c.q < c.q.limit)
    (branch8 e l8 left8 v8)
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  refine ⟨m9,r0 ( r1 ( r2 ( r3 ( r4 ( r5 ( r6 ( r7 ( r8 ( .done _))))))))),⟨l9,?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, go_mem _ _ _ _ _⟩⟩
  all_goals simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,go_other,proceeded,redirected,advance_other,store_other,advance_known,st2,val2,sp2,dst2]

end Libp2p.ChunkTake.RISCV64
