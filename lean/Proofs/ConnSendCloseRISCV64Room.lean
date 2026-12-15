import Proofs.ObservedRISCV64
import Proofs.ConnSendCloseRISCV64Ready
noncomputable section
namespace Libp2p.ConnSendClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem small (e : Boundary c p s) (d : Ready c p s t 3 (c.q.flags) s) (hf : ¬fits c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 3 (some (c.actions,8)),event c.base 4 (some (c.actions+8,8)),event c.base 5 (some (c.actions+16,8)),event c.base 6,event c.base 7,event c.base 8,event c.base 9] u ∧
      Ready c p s u 20 (c.q.flags) s := by
  let t3 := t
  have l3 := d.live
  have fields := e.inputs
  rw [← sameRead p d.mem] at fields
  obtain ⟨flags,size,off,cnt,hd⟩ := fields
  let t4 := advanceRegister c.base 3 t3 .x14 (word c.q.extent)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.actions) (a:=c.actions) (word:=word c.q.extent) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ⟨rfl,.inr (.inl rfl)⟩ (e.actionAligned) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans d.out)) size put14 rfl (by decide) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.actions,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x11).map (fun x => (x + 0#64,8))) = _
    rw [d.out]; simp
  have r11at4 : t4.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected,store_other]
    exact d.out
  let t5 := advanceRegister c.base 4 t4 .x15 (word c.q.offset)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.offset) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ⟨rfl,.inr (.inr (.inl rfl))⟩ (aligned_offset _ 8 e.actionAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at4)) off put15 rfl (by decide) rfl
  have edge4 : Recorded c (event c.base 4 (some (c.actions+8,8))) t4 t5 := by
    apply h4.recorded
    change event c.base 4 ((t4.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [r11at4]; rfl
  have r11at5 : t5.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.out
  let t6 := advanceRegister c.base 5 t5 .x16 (word c.q.count)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.actions) (a:=c.actions+16) (word:=word c.q.count) e
    (.Regidx 11) (.Regidx 16) 16 .x16 id rfl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩ (aligned_offset _ 16 e.actionAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at5)) cnt put16 rfl (by decide) rfl
  have edge5 : Recorded c (event c.base 5 (some (c.actions+16,8))) t5 t6 := by
    apply h5.recorded
    change event c.base 5 ((t5.regs.get? .x11).map (fun x => (x + 16#64,8))) = _
    rw [r11at5]; rfl
  have r15at6 : t6.regs.get? .x15 = some (word c.q.offset) := by
    simp (disch := decide) only [t6,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let m6 := prepared c.base 6 t6
  have lhs6 := reg15 m6 _ ((prepare_read (by decide)).trans r15at6)
  have rhs6 := reg16 m6 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex6 := Observed.RISCV64.execute_add m6 _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _ lhs6 rhs6 (put15 m6 _)
  let t7 := advanceRegister c.base 6 t6 .x15 (word c.q.offset + word c.q.count)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x15 (word c.q.offset + word c.q.count) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  have r14at7 : t7.regs.get? .x14 = some (word c.q.extent) := by
    simp (disch := decide) only [t7,t6,t5,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let m7 := prepared c.base 7 t7
  have lhs7 := reg14 m7 _ ((prepare_read (by decide)).trans r14at7)
  have rhs7 := reg15 m7 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex7 := Observed.RISCV64.execute_sub m7 _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _ lhs7 rhs7 (put14 m7 _)
  rw [roomEq e.valid] at ex7
  let t8 := advanceRegister c.base 7 t7 .x14 (word (room c.q))
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x14 (word (room c.q)) rfl (by decide) rfl ex7
  have edge7 : Recorded c (event c.base 7) t7 t8 := h7.recorded rfl
  let m8 := prepared c.base 8 t8
  have ex8 := Observed.RISCV64.execute_addi m8 _ (.Regidx 0) (.Regidx 17) 24 0 rfl (put17 m8 _)
  let t9 := advanceRegister c.base 8 t8 .x17 (24#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x17 (24#64) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  have r14at9 : t9.regs.get? .x14 = some (word (room c.q)) := by
    simp (disch := decide) only [t9,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex9 := branch9 e l9 r14at9 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex9
  erw [if_pos ((roomTest e.valid).mpr hf)] at ex9
  let t10 := redirect c.base 9 20 t9
  obtain ⟨h9,l10⟩ := l9.taken (j:=20) e ex9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have r10at10 : t10.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at10 : t10.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r13at10 : t10.regs.get? .x13 = some (c.q.flags) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.flags
  refine ⟨t10,?_,l10,r10at10,r11at10,by intro bad;exact False.elim ((by decide : ¬(20 : Fin 24).val < 12) bad),r13at10,d.mem⟩
  exact edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (.done _)))))))

theorem roomPath (e : Boundary c p s) (d : Ready c p s t 3 (c.q.flags) s) (hf : fits c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 3 (some (c.actions,8)),event c.base 4 (some (c.actions+8,8)),event c.base 5 (some (c.actions+16,8)),event c.base 6,event c.base 7,event c.base 8,event c.base 9] u ∧
      Ready c p s u 10 (c.q.flags) s ∧
      u.regs.get? .x15 = some (word c.q.offset + word c.q.count) ∧
      u.regs.get? .x16 = some (word c.q.count) ∧ u.regs.get? .x17 = some 24#64 := by
  let t3 := t
  have l3 := d.live
  have fields := e.inputs
  rw [← sameRead p d.mem] at fields
  obtain ⟨flags,size,off,cnt,hd⟩ := fields
  let t4 := advanceRegister c.base 3 t3 .x14 (word c.q.extent)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.actions) (a:=c.actions) (word:=word c.q.extent) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ⟨rfl,.inr (.inl rfl)⟩ (e.actionAligned) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans d.out)) size put14 rfl (by decide) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.actions,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x11).map (fun x => (x + 0#64,8))) = _
    rw [d.out]; simp
  have r11at4 : t4.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected,store_other]
    exact d.out
  let t5 := advanceRegister c.base 4 t4 .x15 (word c.q.offset)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.offset) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ⟨rfl,.inr (.inr (.inl rfl))⟩ (aligned_offset _ 8 e.actionAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at4)) off put15 rfl (by decide) rfl
  have edge4 : Recorded c (event c.base 4 (some (c.actions+8,8))) t4 t5 := by
    apply h4.recorded
    change event c.base 4 ((t4.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [r11at4]; rfl
  have r11at5 : t5.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.out
  let t6 := advanceRegister c.base 5 t5 .x16 (word c.q.count)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.actions) (a:=c.actions+16) (word:=word c.q.count) e
    (.Regidx 11) (.Regidx 16) 16 .x16 id rfl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩ (aligned_offset _ 16 e.actionAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at5)) cnt put16 rfl (by decide) rfl
  have edge5 : Recorded c (event c.base 5 (some (c.actions+16,8))) t5 t6 := by
    apply h5.recorded
    change event c.base 5 ((t5.regs.get? .x11).map (fun x => (x + 16#64,8))) = _
    rw [r11at5]; rfl
  have r15at6 : t6.regs.get? .x15 = some (word c.q.offset) := by
    simp (disch := decide) only [t6,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let m6 := prepared c.base 6 t6
  have lhs6 := reg15 m6 _ ((prepare_read (by decide)).trans r15at6)
  have rhs6 := reg16 m6 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex6 := Observed.RISCV64.execute_add m6 _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _ lhs6 rhs6 (put15 m6 _)
  let t7 := advanceRegister c.base 6 t6 .x15 (word c.q.offset + word c.q.count)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x15 (word c.q.offset + word c.q.count) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  have r14at7 : t7.regs.get? .x14 = some (word c.q.extent) := by
    simp (disch := decide) only [t7,t6,t5,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let m7 := prepared c.base 7 t7
  have lhs7 := reg14 m7 _ ((prepare_read (by decide)).trans r14at7)
  have rhs7 := reg15 m7 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex7 := Observed.RISCV64.execute_sub m7 _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _ lhs7 rhs7 (put14 m7 _)
  rw [roomEq e.valid] at ex7
  let t8 := advanceRegister c.base 7 t7 .x14 (word (room c.q))
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x14 (word (room c.q)) rfl (by decide) rfl ex7
  have edge7 : Recorded c (event c.base 7) t7 t8 := h7.recorded rfl
  let m8 := prepared c.base 8 t8
  have ex8 := Observed.RISCV64.execute_addi m8 _ (.Regidx 0) (.Regidx 17) 24 0 rfl (put17 m8 _)
  let t9 := advanceRegister c.base 8 t8 .x17 (24#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x17 (24#64) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  have r14at9 : t9.regs.get? .x14 = some (word (room c.q)) := by
    simp (disch := decide) only [t9,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex9 := branch9 e l9 r14at9 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex9
  erw [if_neg ((enough e.valid).mpr hf)] at ex9
  let t10 := proceed c.base 9 t9
  obtain ⟨h9,l10⟩ := l9.fall (j:=10) e rfl ex9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have r10at10 : t10.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at10 : t10.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r12at10 : t10.regs.get? .x12 = some (c.input) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  have r13at10 : t10.regs.get? .x13 = some (c.q.flags) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.flags
  have r15at10 : t10.regs.get? .x15 = some (word c.q.offset + word c.q.count) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r16at10 : t10.regs.get? .x16 = some (word c.q.count) := by
    simp (disch := decide) only [t10,t9,t8,t7,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r17at10 : t10.regs.get? .x17 = some (24#64) := by
    simp (disch := decide) only [t10,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t10,?_,⟨l10,r10at10,r11at10,fun _ => r12at10,r13at10,d.mem⟩,r15at10,r16at10,r17at10⟩
  exact edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (.done _)))))))


end Libp2p.ConnSendClose.RISCV64
