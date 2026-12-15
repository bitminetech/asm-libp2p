import Proofs.HeapAllocRISCV64Frame
noncomputable section
namespace Libp2p.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


variable {k j pos : Nat}

theorem runAdvance (e : Boundary c p s) (lo : 6 ≤ j) (le : j ≤ k) (hi : k < c.q.top) (empty : c.q.first k = none)
    (h : Seeking c p s t j k) :
    ∃ u, Segment c.base c.caller t (record c (.advance k)) u ∧ Seeking c p s u j (k+1) ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (edits c.q (.advance k))).mem := by
  let t0 := t
  have l0 := h.live
  have low := Nat.le_trans lo le
  have top : k ≤ c.q.top := Nat.le_of_lt hi
  have hs := headSlot e.valid top
  have entry := e.fields.first _ low top
  rw [empty] at entry
  change _ = nilLink at entry
  have eq14 : (c.state+word (head k)) + 0#64 = c.state+word (head k) := by rw [BitVec.add_zero]
  have read14 : loadWord p t0 (c.state+word (head k)) = nilLink := by
    rw [sameRead p (show t0.mem = s.mem from h.mem)]
    exact entry
  let t1 := advanceRegister c.base 14 t0 .x17 (nilLink)
  obtain ⟨h14,l1⟩ := l0.load (j:=15) (ptr:=(c.state+word (head k))) (a:=c.state+word (head k)) (word:=nilLink) e
    (.Regidx 15) (.Regidx 17) 0 .x17 id rfl (readSlot (hs)) (aligned_offset _ (head k) e.stateAligned (hs).1) eq14
    (reg15 _ _ ((prepare_read (by decide)).trans h.hd)) read14 put17 rfl (by decide) rfl
  have edge14 : Recorded c (event c.base 14 (some (c.state+word (head k),8))) t0 t1 := by
    apply h14.recorded
    change event c.base 14 ((t0.regs.get? .x15).map (fun x => (x + 0#64,8))) = _
    rw [h.hd,Option.map_some,eq14]
  have at1_17 : t1.regs.get? .x17 = some (nilLink) := advance_known _ _ _ _ _ (by decide)
  have at1_7 : t1.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact h.nil
  have ex15 := branch15 e l1 at1_17 at1_7
  have test15 : ¬((nilLink) ≠ (nilLink)) := fun g => g rfl
  dsimp only at ex15
  erw [if_neg test15] at ex15
  let t2 := proceed c.base 15 t1
  obtain ⟨h15,l2⟩ := l1.fall (j:=16) e rfl ex15
  have edge15 : Recorded c (event c.base 15) t1 t2 := h15.recorded rfl
  have at2_14 : t2.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.width
  have at2_16 : t2.regs.get? .x16 = some (word c.q.capacity) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.cap
  have ex16 := branch16 e l2 at2_14 at2_16
  have test16 : ¬((word (2^k)) = (word c.q.capacity)) := Ne.symm (widthsNe hi (Nat.le_trans e.valid.upper (by decide)))
  dsimp only at ex16
  erw [if_neg test16] at ex16
  let t3 := proceed c.base 16 t2
  obtain ⟨h16,l3⟩ := l2.fall (j:=17) e rfl ex16
  have edge16 : Recorded c (event c.base 16) t2 t3 := h16.recorded rfl
  have at3_13 : t3.regs.get? .x13 = some (word k) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.ord
  have ex17 := Observed.RISCV64.execute_addi (prepared c.base 17 t3) _ (.Regidx 13) (.Regidx 13) (1) (word k) (reg13 _ _ ((prepare_read (by decide)).trans at3_13)) (put13 _ _)
  have value17 : (word k) + sign_extend (m:=64) (1#12) = word (k+1) := (BitVec.ofNat_add ..).symm
  erw [value17] at ex17
  let t4 := advanceRegister c.base 17 t3 .x13 (word (k+1))
  obtain ⟨h17,l4⟩ := l3.writeReg (j:=18) e .x13 (word (k+1)) rfl (by decide) rfl ex17
  have edge17 : Recorded c (event c.base 17) t3 t4 := h17.recorded rfl
  have at4_13 : t4.regs.get? .x13 = some (word (k+1)) := advance_known _ _ _ _ _ (by decide)
  have at4_14 : t4.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t4,t3,advance_other,proceeded,redirected,store_other]
    exact at2_14
  have ex18 := Observed.RISCV64.execute_add (prepared c.base 18 t4) _ (.Regidx 14) (.Regidx 14) (.Regidx 14)
    (word (2^k)) (word (2^k)) (reg14 _ _ ((prepare_read (by decide)).trans at4_14)) (reg14 _ _ ((prepare_read (by decide)).trans at4_14)) (put14 _ _)
  have value18 : (word (2^k)) + (word (2^k)) = word (2^(k+1)) := nextWidth k
  erw [value18] at ex18
  let t5 := advanceRegister c.base 18 t4 .x14 (word (2^(k+1)))
  obtain ⟨h18,l5⟩ := l4.writeReg (j:=19) e .x14 (word (2^(k+1))) rfl (by decide) rfl ex18
  have edge18 : Recorded c (event c.base 18) t4 t5 := h18.recorded rfl
  have at5_14 : t5.regs.get? .x14 = some (word (2^(k+1))) := advance_known _ _ _ _ _ (by decide)
  have at5_15 : t5.regs.get? .x15 = some (c.state+word (head k)) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.hd
  have ex19 := Observed.RISCV64.execute_addi (prepared c.base 19 t5) _ (.Regidx 15) (.Regidx 15) (8) (c.state+word (head k)) (reg15 _ _ ((prepare_read (by decide)).trans at5_15)) (put15 _ _)
  have value19 : (c.state+word (head k)) + sign_extend (m:=64) (8#12) = c.state+word (head (k+1)) := by rw [BitVec.add_assoc,←nextHead];rfl
  erw [value19] at ex19
  let t6 := advanceRegister c.base 19 t5 .x15 (c.state+word (head (k+1)))
  obtain ⟨h19,l6⟩ := l5.writeReg (j:=20) e .x15 (c.state+word (head (k+1))) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t5 t6 := h19.recorded rfl
  have at6_15 : t6.regs.get? .x15 = some (c.state+word (head (k+1))) := advance_known _ _ _ _ _ (by decide)
  let t7 := redirect c.base 20 14 t6
  obtain ⟨h20,l7⟩ := l6.taken (j:=14) e (jump20 e l6)
  have edge20 : Recorded c (event c.base 20) t6 t7 := h20.recorded rfl
  have at7_10 : t7.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.state
  have at7_11 : t7.regs.get? .x11 = some (word (2^j)) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.req
  have at7_13 : t7.regs.get? .x13 = some (word (k+1)) := by
    simp (disch := decide) only [t7,t6,t5,advance_other,proceeded,redirected,store_other]
    exact at4_13
  have at7_14 : t7.regs.get? .x14 = some (word (2^(k+1))) := by
    simp (disch := decide) only [t7,t6,advance_other,proceeded,redirected,store_other]
    exact at5_14
  have at7_15 : t7.regs.get? .x15 = some (c.state+word (head (k+1))) := by
    simp (disch := decide) only [t7,advance_other,proceeded,redirected,store_other]
    exact at6_15
  have at7_16 : t7.regs.get? .x16 = some (word c.q.capacity) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,advance_other,proceeded,redirected,store_other]
    exact at2_16
  have at7_12 : t7.regs.get? .x12 = some (c.output) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.dst
  have at7_7 : t7.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact at1_7
  exact ⟨t7,edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (edge20 (.done _))))))),⟨⟨l7,at7_10,at7_11,at7_13,at7_14,at7_15,at7_16⟩,at7_12,at7_7,h.mem⟩,rfl⟩

end Libp2p.HeapAlloc.RISCV64
