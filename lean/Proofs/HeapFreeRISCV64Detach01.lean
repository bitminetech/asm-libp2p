import Proofs.HeapFreeRISCV64Loop
import Proofs.ObservedRISCV64
noncomputable section
namespace Libp2p.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem checkDetach01 (e : Boundary c p s) (l26 : Live c p s t 26)
    {k : Block} (h : Loop c k t) (_fit : k.InHeap c.q)
    (l : Linked c.q k.order k.buddy) (hd : Holds (loadWord p t) c.state (joinFields c.q k))
    (bd : t.regs.get? .x5 = some (word k.buddy))
    (ba : t.regs.get? .x6 = some (c.state+word (c.q.start+k.buddy)))
    (hp : c.q.prev k.buddy = none)
    {y : Nat} (hn : c.q.next k.buddy = some y) :
    ∃ u, Segment c.base c.caller t (detach c k) u ∧ Live c p s u 37 ∧
      Loop c k u ∧ u.regs.get? .x5 = some (word k.buddy) ∧
      u.mem = (applyEdits (storeWord p) c.state t (unlink c.q k)).mem := by
  have v := e.valid
  have hdr := inside l.1
  have s0 := slotTag v hdr
  have s1 := slotBlock v hdr 8 (by decide) (by decide)
  have s2 := slotBlock v hdr 16 (by decide) (by decide)
  have nxt := hd.cons.2.cons.1
  have prv := hd.cons.2.cons.2.cons.1
  simp only [hp,hn,link,Option.elim_none,Option.elim_some] at prv nxt
  have s3 := slotHead v _fit

  have next := l.2.2.1
  rw [hn] at next
  have nn := notNil v (inside next.1)
  have s4 := slotBlock v (inside next.1) 16 (by decide) (by decide)
  have addr26 : (c.state+word (c.q.start+k.buddy)) + sign_extend (m := 64) (8#12) = c.state+word (c.q.start+k.buddy+8) := (plus c.state _ 8)
  let t27 := advanceRegister c.base 26 t .x7 (word y)
  obtain ⟨h26,l27⟩ := l26.load (j := 27) (word := word y) (ptr := c.state+word (c.q.start+k.buddy)) (a := c.state+word (c.q.start+k.buddy+8)) e
    (.Regidx 6) (.Regidx 7) 8 .x7 (fun w => w) rfl ⟨rfl,Or.inr ⟨_, s1,rfl⟩⟩
    (aligned_offset _ _ e.stateAligned s1.1) addr26 (reg6 _ _ ((prepare_read (by decide)).trans ba))
    (nxt) put7 rfl (by decide) rfl
  have edge26 : Recorded c (event c.base 26 (some (c.state+word (c.q.start+k.buddy+8),8))) t t27 := by
    apply h26.recorded
    change event c.base 26 ((t.regs.get? .x6).map (fun x => (x + sign_extend (m := 64) (8#12),8))) = _
    rw [ba]
    simp only [Option.map_some,addr26]
  have r27_5 : t27.regs.get? .x5 = some (word k.buddy) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans bd
  have r27_6 : t27.regs.get? .x6 = some (c.state+word (c.q.start+k.buddy)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ba
  have r27_7 : t27.regs.get? .x7 = some (word y) := advance_known _ _ _ _ _ (by decide)
  have r27_11 : t27.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.mask
  have r27_12 : t27.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.heap
  have r27_13 : t27.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.pos
  have r27_14 : t27.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.size
  have r27_15 : t27.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.cap
  have r27_16 : t27.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.order
  have r27_17 : t27.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.list
  have r27_30 : t27.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.nil
  have addr27 : (c.state+word (c.q.start+k.buddy)) + sign_extend (m := 64) (16#12) = c.state+word (c.q.start+k.buddy+16) := (plus c.state _ 16)
  let t28 := advanceRegister c.base 27 t27 .x28 (nilLink)
  obtain ⟨h27,l28⟩ := l27.load (j := 28) (word := nilLink) (ptr := c.state+word (c.q.start+k.buddy)) (a := c.state+word (c.q.start+k.buddy+16)) e
    (.Regidx 6) (.Regidx 28) 16 .x28 (fun w => w) rfl ⟨rfl,Or.inr ⟨_, s2,rfl⟩⟩
    (aligned_offset _ _ e.stateAligned s2.1) addr27 (reg6 _ _ ((prepare_read (by decide)).trans r27_6))
    (prv) put28 rfl (by decide) rfl
  have edge27 : Recorded c (event c.base 27 (some (c.state+word (c.q.start+k.buddy+16),8))) t27 t28 := by
    apply h27.recorded
    change event c.base 27 ((t27.regs.get? .x6).map (fun x => (x + sign_extend (m := 64) (16#12),8))) = _
    rw [r27_6]
    simp only [Option.map_some,addr27]
  have r28_5 : t28.regs.get? .x5 = some (word k.buddy) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_5
  have r28_6 : t28.regs.get? .x6 = some (c.state+word (c.q.start+k.buddy)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_6
  have r28_7 : t28.regs.get? .x7 = some (word y) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_7
  have r28_11 : t28.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_11
  have r28_12 : t28.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_12
  have r28_13 : t28.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_13
  have r28_14 : t28.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_14
  have r28_15 : t28.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_15
  have r28_16 : t28.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_16
  have r28_17 : t28.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_17
  have r28_28 : t28.regs.get? .x28 = some (nilLink) := advance_known _ _ _ _ _ (by decide)
  have r28_30 : t28.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r27_30
  have addr28 : (c.state+word (c.q.start+k.buddy)) + sign_extend (m := 64) (0#12) = c.state+word (c.q.start+k.buddy) := (BitVec.add_zero _)
  let t29 := storeAdvanced p c.base 28 t28 (c.state+word (c.q.start+k.buddy)) (word k.order)
  obtain ⟨h28,l29⟩ := l28.store (j := 29) (word := word k.order) (ptr := c.state+word (c.q.start+k.buddy)) (a := c.state+word (c.q.start+k.buddy)) e
    (.Regidx 16) (.Regidx 6) 0 rfl ⟨_, s0,rfl⟩
    (aligned_offset _ _ e.stateAligned s0.1) addr28 (reg6 _ _ ((prepare_read (by decide)).trans r28_6)) (reg16 _ _ ((prepare_read (by decide)).trans r28_16)) rfl
  have edge28 : Recorded c (event c.base 28 (some (c.state+word (c.q.start+k.buddy),8))) t28 t29 := by
    apply h28.recorded
    change event c.base 28 ((t28.regs.get? .x6).map (fun x => (x + sign_extend (m := 64) (0#12),8))) = _
    rw [r28_6]
    simp only [Option.map_some,addr28]
  have r29_5 : t29.regs.get? .x5 = some (word k.buddy) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_5
  have r29_7 : t29.regs.get? .x7 = some (word y) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_7
  have r29_11 : t29.regs.get? .x11 = some (flag) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_11
  have r29_12 : t29.regs.get? .x12 = some (c.state+word c.q.start) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_12
  have r29_13 : t29.regs.get? .x13 = some (word k.pos) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_13
  have r29_14 : t29.regs.get? .x14 = some (word k.size) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_14
  have r29_15 : t29.regs.get? .x15 = some (word c.q.capacity) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_15
  have r29_16 : t29.regs.get? .x16 = some (word k.order) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_16
  have r29_17 : t29.regs.get? .x17 = some (c.state+word (head k.order)) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_17
  have r29_28 : t29.regs.get? .x28 = some (nilLink) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_28
  have r29_30 : t29.regs.get? .x30 = some (nilLink) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r28_30
  have ex29 := branch29 e l29 r29_28 r29_30
  simp only [if_pos (Eq.refl nilLink)] at ex29
  let t33 := redirect c.base 29 33 t29
  obtain ⟨h29,l33⟩ := l29.taken (j := 33) e ex29
  have edge29 : Recorded c (event c.base 29) t29 t33 := h29.recorded rfl
  have r33_5 : t33.regs.get? .x5 = some (word k.buddy) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_5
  have r33_7 : t33.regs.get? .x7 = some (word y) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_7
  have r33_11 : t33.regs.get? .x11 = some (flag) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_11
  have r33_12 : t33.regs.get? .x12 = some (c.state+word c.q.start) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_12
  have r33_13 : t33.regs.get? .x13 = some (word k.pos) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_13
  have r33_14 : t33.regs.get? .x14 = some (word k.size) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_14
  have r33_15 : t33.regs.get? .x15 = some (word c.q.capacity) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_15
  have r33_16 : t33.regs.get? .x16 = some (word k.order) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_16
  have r33_17 : t33.regs.get? .x17 = some (c.state+word (head k.order)) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_17
  have r33_28 : t33.regs.get? .x28 = some (nilLink) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_28
  have r33_30 : t33.regs.get? .x30 = some (nilLink) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r29_30
  have addr33 : (c.state+word (head k.order)) + sign_extend (m := 64) (0#12) = c.state+word (head k.order) := (BitVec.add_zero _)
  let t34 := storeAdvanced p c.base 33 t33 (c.state+word (head k.order)) (word y)
  obtain ⟨h33,l34⟩ := l33.store (j := 34) (word := word y) (ptr := c.state+word (head k.order)) (a := c.state+word (head k.order)) e
    (.Regidx 7) (.Regidx 17) 0 rfl ⟨_, s3,rfl⟩
    (aligned_offset _ _ e.stateAligned s3.1) addr33 (reg17 _ _ ((prepare_read (by decide)).trans r33_17)) (reg7 _ _ ((prepare_read (by decide)).trans r33_7)) rfl
  have edge33 : Recorded c (event c.base 33 (some (c.state+word (head k.order),8))) t33 t34 := by
    apply h33.recorded
    change event c.base 33 ((t33.regs.get? .x17).map (fun x => (x + sign_extend (m := 64) (0#12),8))) = _
    rw [r33_17]
    simp only [Option.map_some,addr33]
  have r34_5 : t34.regs.get? .x5 = some (word k.buddy) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_5
  have r34_7 : t34.regs.get? .x7 = some (word y) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_7
  have r34_11 : t34.regs.get? .x11 = some (flag) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_11
  have r34_12 : t34.regs.get? .x12 = some (c.state+word c.q.start) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_12
  have r34_13 : t34.regs.get? .x13 = some (word k.pos) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_13
  have r34_14 : t34.regs.get? .x14 = some (word k.size) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_14
  have r34_15 : t34.regs.get? .x15 = some (word c.q.capacity) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_15
  have r34_16 : t34.regs.get? .x16 = some (word k.order) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_16
  have r34_17 : t34.regs.get? .x17 = some (c.state+word (head k.order)) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_17
  have r34_28 : t34.regs.get? .x28 = some (nilLink) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_28
  have r34_30 : t34.regs.get? .x30 = some (nilLink) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r33_30
  have ex34 := branch34 e l34 r34_7 r34_30
  simp only [if_neg (nn)] at ex34
  let t35 := proceed c.base 34 t34
  obtain ⟨h34,l35⟩ := l34.fall (j := 35) e rfl ex34
  have edge34 : Recorded c (event c.base 34) t34 t35 := h34.recorded rfl
  have r35_5 : t35.regs.get? .x5 = some (word k.buddy) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_5
  have r35_7 : t35.regs.get? .x7 = some (word y) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_7
  have r35_11 : t35.regs.get? .x11 = some (flag) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_11
  have r35_12 : t35.regs.get? .x12 = some (c.state+word c.q.start) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_12
  have r35_13 : t35.regs.get? .x13 = some (word k.pos) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_13
  have r35_14 : t35.regs.get? .x14 = some (word k.size) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_14
  have r35_15 : t35.regs.get? .x15 = some (word c.q.capacity) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_15
  have r35_16 : t35.regs.get? .x16 = some (word k.order) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_16
  have r35_17 : t35.regs.get? .x17 = some (c.state+word (head k.order)) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_17
  have r35_28 : t35.regs.get? .x28 = some (nilLink) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_28
  have r35_30 : t35.regs.get? .x30 = some (nilLink) := (proceeded _ _ _ _ (by decide) (by decide)).trans r34_30
  let t36 := advanceRegister c.base 35 t35 .x6 (c.state+word (c.q.start+y))
  have ex35 := Observed.RISCV64.execute_add (prepared c.base 35 t35) _ (.Regidx 7) (.Regidx 12) (.Regidx 6) (c.state+word c.q.start) (word y)
    (reg12 _ _ ((prepare_read (by decide)).trans r35_12)) (reg7 _ _ ((prepare_read (by decide)).trans r35_7)) (put6 _ _)
  have val35 : (c.state+word c.q.start) + (word y) = c.state+word (c.q.start+y) := plus _ _ _
  rw [val35] at ex35
  obtain ⟨h35,l36⟩ := l35.writeReg (j := 36) e .x6 (c.state+word (c.q.start+y)) rfl (by decide) rfl ex35
  have edge35 : Recorded c (event c.base 35) t35 t36 := h35.recorded rfl
  have r36_5 : t36.regs.get? .x5 = some (word k.buddy) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_5
  have r36_6 : t36.regs.get? .x6 = some (c.state+word (c.q.start+y)) := advance_known _ _ _ _ _ (by decide)
  have r36_11 : t36.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_11
  have r36_12 : t36.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_12
  have r36_13 : t36.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_13
  have r36_14 : t36.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_14
  have r36_15 : t36.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_15
  have r36_16 : t36.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_16
  have r36_17 : t36.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_17
  have r36_28 : t36.regs.get? .x28 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_28
  have r36_30 : t36.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r35_30
  have addr36 : (c.state+word (c.q.start+y)) + sign_extend (m := 64) (16#12) = c.state+word (c.q.start+y+16) := (plus c.state _ 16)
  let t37 := storeAdvanced p c.base 36 t36 (c.state+word (c.q.start+y+16)) (nilLink)
  obtain ⟨h36,l37⟩ := l36.store (j := 37) (word := nilLink) (ptr := c.state+word (c.q.start+y)) (a := c.state+word (c.q.start+y+16)) e
    (.Regidx 28) (.Regidx 6) 16 rfl ⟨_, s4,rfl⟩
    (aligned_offset _ _ e.stateAligned s4.1) addr36 (reg6 _ _ ((prepare_read (by decide)).trans r36_6)) (reg28 _ _ ((prepare_read (by decide)).trans r36_28)) rfl
  have edge36 : Recorded c (event c.base 36 (some (c.state+word (c.q.start+y+16),8))) t36 t37 := by
    apply h36.recorded
    change event c.base 36 ((t36.regs.get? .x6).map (fun x => (x + sign_extend (m := 64) (16#12),8))) = _
    rw [r36_6]
    simp only [Option.map_some,addr36]
  have r37_5 : t37.regs.get? .x5 = some (word k.buddy) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r36_5
  have r37_11 : t37.regs.get? .x11 = some (flag) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r36_11
  have r37_12 : t37.regs.get? .x12 = some (c.state+word c.q.start) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r36_12
  have r37_13 : t37.regs.get? .x13 = some (word k.pos) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r36_13
  have r37_14 : t37.regs.get? .x14 = some (word k.size) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r36_14
  have r37_15 : t37.regs.get? .x15 = some (word c.q.capacity) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r36_15
  have r37_16 : t37.regs.get? .x16 = some (word k.order) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r36_16
  have r37_17 : t37.regs.get? .x17 = some (c.state+word (head k.order)) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r36_17
  have r37_30 : t37.regs.get? .x30 = some (nilLink) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r36_30
  refine ⟨t37,?_,l37,?_⟩
  · rw [detach,hp,hn]
    exact edge26 (edge27 (edge28 (edge29 (edge33 (edge34 (edge35 (edge36 (.done _))))))))
  refine ⟨⟨⟨r37_12,r37_14,r37_15,r37_16,r37_17,r37_11,r37_30⟩,r37_13⟩,r37_5,?_⟩
  rw [unlink,hp,hn]
  rfl

end Libp2p.HeapFree.RISCV64
