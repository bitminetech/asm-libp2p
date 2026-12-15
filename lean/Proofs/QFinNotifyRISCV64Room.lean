import Proofs.ObservedRISCV64
import Proofs.QFinNotifyRISCV64Ready
noncomputable section
namespace Libp2p.QFinNotify.RISCV64
open Libp2p.StreamRemoteFin hiding word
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

theorem small (e : Boundary c p s) (d : Ready c p s t 16 (updated c.q) s) (hf : ¬fits c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 16 (some (c.actions,8)),event c.base 17 (some (c.actions+8,8)),event c.base 18 (some (c.actions+16,8)),event c.base 19,event c.base 20,event c.base 21,event c.base 22] u ∧
      Ready c p s u 34 (updated c.q) s := by
  let t16 := t
  have l16 := d.live
  have fields := e.inputs
  rw [← sameRead p d.mem] at fields
  obtain ⟨flags,kind,size,off,cnt,hd⟩ := fields
  let t17 := advanceRegister c.base 16 t16 .x14 (word c.q.extent)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.actions) (a:=c.actions) (word:=word c.q.extent) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ⟨rfl,.inr (.inr (.inl rfl))⟩ (e.actionAligned) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans d.out)) size put14 rfl (by decide) rfl
  have edge16 : Recorded c (event c.base 16 (some (c.actions,8))) t16 t17 := by
    apply h16.recorded
    change event c.base 16 ((t16.regs.get? .x11).map (fun x => (x + 0#64,8))) = _
    rw [d.out]; simp
  have r11at17 : t17.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t17,advance_other,proceeded,redirected,store_other]
    exact d.out
  let t18 := advanceRegister c.base 17 t17 .x15 (word c.q.offset)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.offset) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩ (aligned_offset _ 8 e.actionAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at17)) off put15 rfl (by decide) rfl
  have edge17 : Recorded c (event c.base 17 (some (c.actions+8,8))) t17 t18 := by
    apply h17.recorded
    change event c.base 17 ((t17.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [r11at17]; rfl
  have r11at18 : t18.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t18,t17,advance_other,proceeded,redirected,store_other]
    exact d.out
  let t19 := advanceRegister c.base 18 t18 .x16 (word c.q.count)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.actions) (a:=c.actions+16) (word:=word c.q.count) e
    (.Regidx 11) (.Regidx 16) 16 .x16 id rfl ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩ (aligned_offset _ 16 e.actionAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at18)) cnt put16 rfl (by decide) rfl
  have edge18 : Recorded c (event c.base 18 (some (c.actions+16,8))) t18 t19 := by
    apply h18.recorded
    change event c.base 18 ((t18.regs.get? .x11).map (fun x => (x + 16#64,8))) = _
    rw [r11at18]; rfl
  have r15at19 : t19.regs.get? .x15 = some (word c.q.offset) := by
    simp (disch := decide) only [t19,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let m19 := prepared c.base 19 t19
  have lhs19 := reg15 m19 _ ((prepare_read (by decide)).trans r15at19)
  have rhs19 := reg16 m19 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex19 := Observed.RISCV64.execute_add m19 _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _ lhs19 rhs19 (put15 m19 _)
  let t20 := advanceRegister c.base 19 t19 .x15 (word c.q.offset + word c.q.count)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x15 (word c.q.offset + word c.q.count) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t19 t20 := h19.recorded rfl
  have r14at20 : t20.regs.get? .x14 = some (word c.q.extent) := by
    simp (disch := decide) only [t20,t19,t18,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let m20 := prepared c.base 20 t20
  have lhs20 := reg14 m20 _ ((prepare_read (by decide)).trans r14at20)
  have rhs20 := reg15 m20 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex20 := Observed.RISCV64.execute_sub m20 _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _ lhs20 rhs20 (put14 m20 _)
  rw [roomEq e.valid] at ex20
  let t21 := advanceRegister c.base 20 t20 .x14 (word (room c.q))
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x14 (word (room c.q)) rfl (by decide) rfl ex20
  have edge20 : Recorded c (event c.base 20) t20 t21 := h20.recorded rfl
  let m21 := prepared c.base 21 t21
  have ex21 := Observed.RISCV64.execute_addi m21 _ (.Regidx 0) (.Regidx 17) 24 0 rfl (put17 m21 _)
  let t22 := advanceRegister c.base 21 t21 .x17 (24#64)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x17 (24#64) rfl (by decide) rfl ex21
  have edge21 : Recorded c (event c.base 21) t21 t22 := h21.recorded rfl
  have r14at22 : t22.regs.get? .x14 = some (word (room c.q)) := by
    simp (disch := decide) only [t22,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex22 := branch22 e l22 r14at22 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex22
  erw [if_pos ((roomTest e.valid).mpr hf)] at ex22
  let t23 := redirect c.base 22 34 t22
  obtain ⟨h22,l23⟩ := l22.taken (j:=34) e ex22
  have edge22 : Recorded c (event c.base 22) t22 t23 := h22.recorded rfl
  have r10at23 : t23.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t23,t22,t21,t20,t19,t18,t17,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at23 : t23.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t23,t22,t21,t20,t19,t18,t17,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r13at23 : t23.regs.get? .x13 = some (updated c.q) := by
    simp (disch := decide) only [t23,t22,t21,t20,t19,t18,t17,advance_other,proceeded,redirected,store_other]
    exact d.flags
  refine ⟨t23,?_,l23,r10at23,r11at23,by intro bad;exact False.elim ((by decide : ¬(34 : Fin 36).val < 25) bad),r13at23,d.mem⟩
  exact edge16 (edge17 (edge18 (edge19 (edge20 (edge21 (edge22 (.done _)))))))

theorem roomPath (e : Boundary c p s) (d : Ready c p s t 16 (updated c.q) s) (hf : fits c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 16 (some (c.actions,8)),event c.base 17 (some (c.actions+8,8)),event c.base 18 (some (c.actions+16,8)),event c.base 19,event c.base 20,event c.base 21,event c.base 22] u ∧
      Ready c p s u 23 (updated c.q) s ∧
      u.regs.get? .x15 = some (word c.q.offset + word c.q.count) ∧
      u.regs.get? .x16 = some (word c.q.count) ∧ u.regs.get? .x17 = some 24#64 := by
  let t16 := t
  have l16 := d.live
  have fields := e.inputs
  rw [← sameRead p d.mem] at fields
  obtain ⟨flags,kind,size,off,cnt,hd⟩ := fields
  let t17 := advanceRegister c.base 16 t16 .x14 (word c.q.extent)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.actions) (a:=c.actions) (word:=word c.q.extent) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ⟨rfl,.inr (.inr (.inl rfl))⟩ (e.actionAligned) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans d.out)) size put14 rfl (by decide) rfl
  have edge16 : Recorded c (event c.base 16 (some (c.actions,8))) t16 t17 := by
    apply h16.recorded
    change event c.base 16 ((t16.regs.get? .x11).map (fun x => (x + 0#64,8))) = _
    rw [d.out]; simp
  have r11at17 : t17.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t17,advance_other,proceeded,redirected,store_other]
    exact d.out
  let t18 := advanceRegister c.base 17 t17 .x15 (word c.q.offset)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.offset) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩ (aligned_offset _ 8 e.actionAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at17)) off put15 rfl (by decide) rfl
  have edge17 : Recorded c (event c.base 17 (some (c.actions+8,8))) t17 t18 := by
    apply h17.recorded
    change event c.base 17 ((t17.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [r11at17]; rfl
  have r11at18 : t18.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t18,t17,advance_other,proceeded,redirected,store_other]
    exact d.out
  let t19 := advanceRegister c.base 18 t18 .x16 (word c.q.count)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.actions) (a:=c.actions+16) (word:=word c.q.count) e
    (.Regidx 11) (.Regidx 16) 16 .x16 id rfl ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩ (aligned_offset _ 16 e.actionAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at18)) cnt put16 rfl (by decide) rfl
  have edge18 : Recorded c (event c.base 18 (some (c.actions+16,8))) t18 t19 := by
    apply h18.recorded
    change event c.base 18 ((t18.regs.get? .x11).map (fun x => (x + 16#64,8))) = _
    rw [r11at18]; rfl
  have r15at19 : t19.regs.get? .x15 = some (word c.q.offset) := by
    simp (disch := decide) only [t19,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let m19 := prepared c.base 19 t19
  have lhs19 := reg15 m19 _ ((prepare_read (by decide)).trans r15at19)
  have rhs19 := reg16 m19 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex19 := Observed.RISCV64.execute_add m19 _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _ lhs19 rhs19 (put15 m19 _)
  let t20 := advanceRegister c.base 19 t19 .x15 (word c.q.offset + word c.q.count)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x15 (word c.q.offset + word c.q.count) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t19 t20 := h19.recorded rfl
  have r14at20 : t20.regs.get? .x14 = some (word c.q.extent) := by
    simp (disch := decide) only [t20,t19,t18,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let m20 := prepared c.base 20 t20
  have lhs20 := reg14 m20 _ ((prepare_read (by decide)).trans r14at20)
  have rhs20 := reg15 m20 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex20 := Observed.RISCV64.execute_sub m20 _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _ lhs20 rhs20 (put14 m20 _)
  rw [roomEq e.valid] at ex20
  let t21 := advanceRegister c.base 20 t20 .x14 (word (room c.q))
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x14 (word (room c.q)) rfl (by decide) rfl ex20
  have edge20 : Recorded c (event c.base 20) t20 t21 := h20.recorded rfl
  let m21 := prepared c.base 21 t21
  have ex21 := Observed.RISCV64.execute_addi m21 _ (.Regidx 0) (.Regidx 17) 24 0 rfl (put17 m21 _)
  let t22 := advanceRegister c.base 21 t21 .x17 (24#64)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x17 (24#64) rfl (by decide) rfl ex21
  have edge21 : Recorded c (event c.base 21) t21 t22 := h21.recorded rfl
  have r14at22 : t22.regs.get? .x14 = some (word (room c.q)) := by
    simp (disch := decide) only [t22,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex22 := branch22 e l22 r14at22 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex22
  erw [if_neg ((enough e.valid).mpr hf)] at ex22
  let t23 := proceed c.base 22 t22
  obtain ⟨h22,l23⟩ := l22.fall (j:=23) e rfl ex22
  have edge22 : Recorded c (event c.base 22) t22 t23 := h22.recorded rfl
  have r10at23 : t23.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t23,t22,t21,t20,t19,t18,t17,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at23 : t23.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t23,t22,t21,t20,t19,t18,t17,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r5at23 : t23.regs.get? .x5 = some (c.input) := by
    simp (disch := decide) only [t23,t22,t21,t20,t19,t18,t17,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  have r13at23 : t23.regs.get? .x13 = some (updated c.q) := by
    simp (disch := decide) only [t23,t22,t21,t20,t19,t18,t17,advance_other,proceeded,redirected,store_other]
    exact d.flags
  have r15at23 : t23.regs.get? .x15 = some (word c.q.offset + word c.q.count) := by
    simp (disch := decide) only [t23,t22,t21,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r16at23 : t23.regs.get? .x16 = some (word c.q.count) := by
    simp (disch := decide) only [t23,t22,t21,t20,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r17at23 : t23.regs.get? .x17 = some (24#64) := by
    simp (disch := decide) only [t23,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t23,?_,⟨l23,r10at23,r11at23,fun _ => r5at23,r13at23,d.mem⟩,r15at23,r16at23,r17at23⟩
  exact edge16 (edge17 (edge18 (edge19 (edge20 (edge21 (edge22 (.done _)))))))

end Libp2p.QFinNotify.RISCV64
