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

theorem app (e : Boundary c p s) (d : Ready c p s t 7 (marked c.q) s) (ha : c.q.kind = 3#64) :
    ∃ u, Segment c.base c.caller t [event c.base 7 (some (c.state+32,8)),event c.base 8,event c.base 9] u ∧
      Ready c p s u 14 (marked c.q) s := by
  let t7 := t
  have l7 := d.live
  have fields := e.inputs
  rw [← sameRead p d.mem] at fields
  obtain ⟨flags,kind,size,off,cnt,hd⟩ := fields
  let t8 := advanceRegister c.base 7 t7 .x14 (c.q.kind)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.state) (a:=c.state+32) (word:=c.q.kind) e
    (.Regidx 10) (.Regidx 14) 32 .x14 id rfl ⟨rfl,.inr (.inl rfl)⟩ (aligned_offset _ 32 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans d.st)) kind put14 rfl (by decide) rfl
  have edge7 : Recorded c (event c.base 7 (some (c.state+32,8))) t7 t8 := by
    apply h7.recorded
    change event c.base 7 ((t7.regs.get? .x10).map (fun x => (x + 32#64,8))) = _
    rw [d.st]; rfl
  let m8 := prepared c.base 8 t8
  have ex8 := Observed.RISCV64.execute_addi m8 _ (.Regidx 0) (.Regidx 15) 3 0 rfl (put15 m8 _)
  let t9 := advanceRegister c.base 8 t8 .x15 (3#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x15 (3#64) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  have r14at9 : t9.regs.get? .x14 = some (c.q.kind) := by
    simp (disch := decide) only [t9,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex9 := branch9 e l9 r14at9 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex9
  erw [if_pos ha] at ex9
  let t10 := redirect c.base 9 14 t9
  obtain ⟨h9,l10⟩ := l9.taken (j:=14) e ex9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have r10at10 : t10.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at10 : t10.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r5at10 : t10.regs.get? .x5 = some (c.input) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  have r13at10 : t10.regs.get? .x13 = some (marked c.q) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact d.flags
  refine ⟨t10,?_,l10,r10at10,r11at10,fun _ => r5at10,r13at10,d.mem⟩
  exact edge7 (edge8 (edge9 (.done _)))

theorem other (e : Boundary c p s) (d : Ready c p s t 7 (marked c.q) s) (ha : ¬c.q.kind = 3#64) :
    ∃ u, Segment c.base c.caller t [event c.base 7 (some (c.state+32,8)),event c.base 8,event c.base 9] u ∧
      Ready c p s u 10 (marked c.q) s ∧ u.regs.get? .x14 = some c.q.kind := by
  let t7 := t
  have l7 := d.live
  have fields := e.inputs
  rw [← sameRead p d.mem] at fields
  obtain ⟨flags,kind,size,off,cnt,hd⟩ := fields
  let t8 := advanceRegister c.base 7 t7 .x14 (c.q.kind)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.state) (a:=c.state+32) (word:=c.q.kind) e
    (.Regidx 10) (.Regidx 14) 32 .x14 id rfl ⟨rfl,.inr (.inl rfl)⟩ (aligned_offset _ 32 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans d.st)) kind put14 rfl (by decide) rfl
  have edge7 : Recorded c (event c.base 7 (some (c.state+32,8))) t7 t8 := by
    apply h7.recorded
    change event c.base 7 ((t7.regs.get? .x10).map (fun x => (x + 32#64,8))) = _
    rw [d.st]; rfl
  let m8 := prepared c.base 8 t8
  have ex8 := Observed.RISCV64.execute_addi m8 _ (.Regidx 0) (.Regidx 15) 3 0 rfl (put15 m8 _)
  let t9 := advanceRegister c.base 8 t8 .x15 (3#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x15 (3#64) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  have r14at9 : t9.regs.get? .x14 = some (c.q.kind) := by
    simp (disch := decide) only [t9,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex9 := branch9 e l9 r14at9 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex9
  erw [if_neg ha] at ex9
  let t10 := proceed c.base 9 t9
  obtain ⟨h9,l10⟩ := l9.fall (j:=10) e rfl ex9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have r10at10 : t10.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at10 : t10.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r5at10 : t10.regs.get? .x5 = some (c.input) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  have r13at10 : t10.regs.get? .x13 = some (marked c.q) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact d.flags
  have r14at10 : t10.regs.get? .x14 = some (c.q.kind) := by
    simp (disch := decide) only [t10,t9,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t10,?_,⟨l10,r10at10,r11at10,fun _ => r5at10,r13at10,d.mem⟩,r14at10⟩
  exact edge7 (edge8 (edge9 (.done _)))

theorem ignore (e : Boundary c p s) (d : Ready c p s t 10 (marked c.q) s) (hm : ¬mirror c.q) (k : t.regs.get? .x14 = some c.q.kind) :
    ∃ u, Segment c.base c.caller t [event c.base 10,event c.base 11] u ∧
      Ready c p s u 31 (updated c.q) s := by
  let t10 := t
  have l10 := d.live
  let m10 := prepared c.base 10 t10
  have ex10 := Observed.RISCV64.execute_addi m10 _ (.Regidx 0) (.Regidx 15) 2 0 rfl (put15 m10 _)
  let t11 := advanceRegister c.base 10 t10 .x15 (2#64)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x15 (2#64) rfl (by decide) rfl ex10
  have edge10 : Recorded c (event c.base 10) t10 t11 := h10.recorded rfl
  have r14at11 : t11.regs.get? .x14 = some (c.q.kind) := by
    simp (disch := decide) only [t11,advance_other,proceeded,redirected,store_other]
    exact k
  have ex11 := branch11 e l11 r14at11 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex11
  erw [if_neg hm] at ex11
  let t12 := redirect c.base 11 31 t11
  obtain ⟨h11,l12⟩ := l11.taken (j:=31) e ex11
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  have r10at12 : t12.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t12,t11,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at12 : t12.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t12,t11,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r13at12 : t12.regs.get? .x13 = some (marked c.q) := by
    simp (disch := decide) only [t12,t11,advance_other,proceeded,redirected,store_other]
    exact d.flags
  refine ⟨t12,?_,l12,r10at12,r11at12,by intro bad;exact False.elim ((by decide : ¬(31 : Fin 36).val < 25) bad),by rw [updated,if_neg hm]; exact r13at12,d.mem⟩
  exact edge10 (edge11 (.done _))

theorem both (e : Boundary c p s) (d : Ready c p s t 10 (marked c.q) s) (hm : mirror c.q) (k : t.regs.get? .x14 = some c.q.kind) :
    ∃ u, Segment c.base c.caller t [event c.base 10,event c.base 11] u ∧
      Ready c p s u 12 (marked c.q) s := by
  let t10 := t
  have l10 := d.live
  let m10 := prepared c.base 10 t10
  have ex10 := Observed.RISCV64.execute_addi m10 _ (.Regidx 0) (.Regidx 15) 2 0 rfl (put15 m10 _)
  let t11 := advanceRegister c.base 10 t10 .x15 (2#64)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x15 (2#64) rfl (by decide) rfl ex10
  have edge10 : Recorded c (event c.base 10) t10 t11 := h10.recorded rfl
  have r14at11 : t11.regs.get? .x14 = some (c.q.kind) := by
    simp (disch := decide) only [t11,advance_other,proceeded,redirected,store_other]
    exact k
  have ex11 := branch11 e l11 r14at11 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex11
  erw [if_pos hm] at ex11
  let t12 := proceed c.base 11 t11
  obtain ⟨h11,l12⟩ := l11.fall (j:=12) e rfl ex11
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  have r10at12 : t12.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t12,t11,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at12 : t12.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t12,t11,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r5at12 : t12.regs.get? .x5 = some (c.input) := by
    simp (disch := decide) only [t12,t11,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  have r13at12 : t12.regs.get? .x13 = some (marked c.q) := by
    simp (disch := decide) only [t12,t11,advance_other,proceeded,redirected,store_other]
    exact d.flags
  refine ⟨t12,?_,l12,r10at12,r11at12,fun _ => r5at12,r13at12,d.mem⟩
  exact edge10 (edge11 (.done _))

theorem localFin (e : Boundary c p s) (d : Ready c p s t 12 (marked c.q) s) (hm : mirror c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 12,event c.base 13] u ∧
      Ready c p s u 31 (updated c.q) s := by
  let t12 := t
  have l12 := d.live
  let m12 := prepared c.base 12 t12
  have lhs12 := reg13 m12 _ ((prepare_read (by decide)).trans d.flags)
  have ex12 := BehaviourPenalty.RISCV64.execute_ori m12 _ (.Regidx 13) (.Regidx 13) 8 _ lhs12 (put13 m12 _)
  let t13 := advanceRegister c.base 12 t12 .x13 (marked c.q ||| 8#64)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x13 (marked c.q ||| 8#64) rfl (by decide) rfl ex12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  have ex13 := jump13 e l13
  let t14 := redirect c.base 13 31 t13
  obtain ⟨h13,l14⟩ := l13.taken (j:=31) e ex13
  have edge13 : Recorded c (event c.base 13) t13 t14 := h13.recorded rfl
  have r10at14 : t14.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t14,t13,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at14 : t14.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t14,t13,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r13at14 : t14.regs.get? .x13 = some (marked c.q ||| 8#64) := by
    simp (disch := decide) only [t14,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t14,?_,l14,r10at14,r11at14,by intro bad;exact False.elim ((by decide : ¬(31 : Fin 36).val < 25) bad),by rw [updated,if_pos hm]; exact r13at14,d.mem⟩
  exact edge12 (edge13 (.done _))

end Libp2p.QFinNotify.RISCV64
