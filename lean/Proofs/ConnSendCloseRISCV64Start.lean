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



theorem isQuic (e : Boundary c p s) (hc : quic c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.state+8,8)),event c.base 1,event c.base 2] u ∧
      Ready c p s u 20 (c.q.flags) s := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  have fields := e.inputs
  obtain ⟨flags,size,off,cnt,hd⟩ := fields
  let t1 := advanceRegister c.base 0 t0 .x13 (c.q.flags)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.state) (a:=c.state+8) (word:=c.q.flags) e
    (.Regidx 10) (.Regidx 13) 8 .x13 id rfl ⟨rfl,.inl rfl⟩ (aligned_offset _ 8 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans e.statePtr)) flags put13 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.state+8,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [e.statePtr]; rfl
  let m1 := prepared c.base 1 t1
  have lhs1 := reg13 m1 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex1 := ShellSize.RISCV64.execute_andi m1 _ (.Regidx 13) (.Regidx 14) 1024 _ lhs1 (put14 m1 _)
  let t2 := advanceRegister c.base 1 t1 .x14 (c.q.flags &&& 1024#64)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x14 (c.q.flags &&& 1024#64) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  have ex2 := branch2 e l2 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex2
  erw [if_neg hc] at ex2
  let t3 := redirect c.base 2 20 t2
  obtain ⟨h2,l3⟩ := l2.taken (j:=20) e ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.statePtr
  have r11at3 : t3.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.actionPtr
  have r13at3 : t3.regs.get? .x13 = some (c.q.flags) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t3,?_,l3,r10at3,r11at3,by intro bad;exact False.elim ((by decide : ¬(20 : Fin 24).val < 12) bad),r13at3,rfl⟩
  exact edge0 (edge1 (edge2 (.done _)))

theorem isTcp (e : Boundary c p s) (hc : ¬quic c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.state+8,8)),event c.base 1,event c.base 2] u ∧
      Ready c p s u 3 (c.q.flags) s := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  have fields := e.inputs
  obtain ⟨flags,size,off,cnt,hd⟩ := fields
  let t1 := advanceRegister c.base 0 t0 .x13 (c.q.flags)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.state) (a:=c.state+8) (word:=c.q.flags) e
    (.Regidx 10) (.Regidx 13) 8 .x13 id rfl ⟨rfl,.inl rfl⟩ (aligned_offset _ 8 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans e.statePtr)) flags put13 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.state+8,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [e.statePtr]; rfl
  let m1 := prepared c.base 1 t1
  have lhs1 := reg13 m1 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex1 := ShellSize.RISCV64.execute_andi m1 _ (.Regidx 13) (.Regidx 14) 1024 _ lhs1 (put14 m1 _)
  let t2 := advanceRegister c.base 1 t1 .x14 (c.q.flags &&& 1024#64)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x14 (c.q.flags &&& 1024#64) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  have ex2 := branch2 e l2 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex2
  erw [if_pos (Classical.not_not.mp hc)] at ex2
  let t3 := proceed c.base 2 t2
  obtain ⟨h2,l3⟩ := l2.fall (j:=3) e rfl ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.statePtr
  have r11at3 : t3.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.actionPtr
  have r12at3 : t3.regs.get? .x12 = some (c.input) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.inputPtr
  have r13at3 : t3.regs.get? .x13 = some (c.q.flags) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t3,?_,l3,r10at3,r11at3,fun _ => r12at3,r13at3,rfl⟩
  exact edge0 (edge1 (edge2 (.done _)))


end Libp2p.ConnSendClose.RISCV64
