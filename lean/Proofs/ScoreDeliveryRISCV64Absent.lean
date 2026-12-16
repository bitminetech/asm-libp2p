import Proofs.ScoreDeliveryRISCV64Finish
import Proofs.ScoreDeliveryRISCV64Branch
import Proofs.ObservedRISCV64
import Proofs.ScoreDeliveryReference
import Proofs.KeepOutboundRISCV64CellOps
import Proofs.SlotRISCV64Steps
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem absent (e : Boundary c p s) (he : enabled c.q) (hu : occupied c.q) (hf : ¬configured c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.input+8,8)), event c.base 1 (some (c.state+920,8)), event c.base 2, event c.base 3 (some (c.state+1344,8)), event c.base 4, event c.base 5, event c.base 6, event c.base 7, event c.base 8 (some (topicSlot c.state c.q,8)), event c.base 9, event c.base 10 (some (topicSlot c.state c.q+8,8)), event c.base 11, event c.base 12] u ∧
      Live c p s u 13 ∧ u.mem = s.mem ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ controls u = controls s := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨peer,topic,one,scoring,start,topics,matrix,used,flags,old⟩ := e.inputs
  have aligned : (topicSlot c.state c.q).toNat % 8 = 0 := by
    rw [topicEq]
    exact aligned_offset _ _ e.stateAligned (TopicAt.aligned e.valid.table _)
  let t1 := advanceRegister c.base 0 t0 .x12 (word c.q.topic)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.input) (a:=c.input+8) (word:=word c.q.topic) e
    (.Regidx 11) (.Regidx 12) 8 .x12 id rfl ⟨rfl,Or.inl rfl⟩ (aligned_offset _ 8 e.inputAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans e.inputPtr)) topic put12 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.input+8,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [e.inputPtr]; rfl
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected]
    exact e.statePtr
  let t2 := advanceRegister c.base 1 t1 .x13 (c.q.scoring)
  obtain ⟨h1,l2⟩ := l1.load (j:=2) (ptr:=c.state) (a:=c.state+920) (word:=c.q.scoring) e
    (.Regidx 10) (.Regidx 13) 920 .x13 id rfl ⟨rfl,Or.inr (Or.inl rfl)⟩ (aligned_offset _ 920 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at1)) scoring put13 rfl (by decide) rfl
  have edge1 : Recorded c (event c.base 1 (some (c.state+920,8))) t1 t2 := by
    apply h1.recorded
    change event c.base 1 ((t1.regs.get? .x10).map (fun x => (x + 920#64,8))) = _
    rw [r10at1]; rfl
  have ex2 := branch2 e l2 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex2
  erw [if_neg he] at ex2
  let t3 := proceed c.base 2 t2
  obtain ⟨h2,l3⟩ := l2.fall (j:=3) e rfl ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected]
    exact r10at1
  let t4 := advanceRegister c.base 3 t3 .x13 (word c.q.start)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.state) (a:=c.state+1344) (word:=word c.q.start) e
    (.Regidx 10) (.Regidx 13) 1344 .x13 id rfl ⟨rfl,Or.inr (Or.inr (Or.inl rfl))⟩ (aligned_offset _ 1344 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at3)) start put13 rfl (by decide) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.state+1344,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x10).map (fun x => (x + 1344#64,8))) = _
    rw [r10at3]; rfl
  let m4 := prepared c.base 4 t4
  have ex4 := Observed.RISCV64.execute_addi m4 _ (.Regidx 0) (.Regidx 14) 456 0 rfl (put14 m4 _)
  let t5 := advanceRegister c.base 4 t4 .x14 (456#64)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x14 (456#64) rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  let m5 := prepared c.base 5 t5
  have r12at5 : t5.regs.get? .x12 = some (word c.q.topic) := by
    simp (disch := decide) only [t5,t4,t3,t2,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs5 := (reg12 m5 _ ((prepare_read (by decide)).trans r12at5))
  have ex5 := ShellSize.RISCV64.execute_multiply m5 (.Regidx 12) (.Regidx 14) (.Regidx 14) _ _ _ lhs5 (reg14 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put14 m5 _)
  let t6 := advanceRegister c.base 5 t5 .x14 (word c.q.topic * 456#64)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x14 (word c.q.topic * 456#64) rfl (by decide) rfl ex5
  have edge5 : Recorded c (event c.base 5) t5 t6 := h5.recorded rfl
  let m6 := prepared c.base 6 t6
  have lhs6 := (reg14 m6 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have r13at6 : t6.regs.get? .x13 = some (word c.q.start) := by
    simp (disch := decide) only [t6,t5,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex6 := ShellSize.RISCV64.execute_add m6 (.Regidx 14) (.Regidx 13) (.Regidx 13) _ _ _ lhs6 (reg13 _ _ ((prepare_read (by decide)).trans r13at6)) (put13 m6 _)
  let t7 := advanceRegister c.base 6 t6 .x13 (word c.q.topic * 456 + word c.q.start)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x13 (word c.q.topic * 456 + word c.q.start) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  let m7 := prepared c.base 7 t7
  have r10at7 : t7.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t7,t6,t5,t4,advance_other,proceeded,redirected]
    exact r10at3
  have lhs7 := (reg10 m7 _ ((prepare_read (by decide)).trans r10at7))
  have ex7 := ShellSize.RISCV64.execute_add m7 (.Regidx 10) (.Regidx 13) (.Regidx 13) _ _ _ lhs7 (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put13 m7 _)
  let t8 := advanceRegister c.base 7 t7 .x13 (topicSlot c.state c.q)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x13 (topicSlot c.state c.q) rfl (by decide) rfl ex7
  have edge7 : Recorded c (event c.base 7) t7 t8 := h7.recorded rfl
  let t9 := advanceRegister c.base 8 t8 .x14 (c.q.used)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q) (word:=c.q.used) e
    (.Regidx 13) (.Regidx 14) 0 .x14 id rfl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ aligned (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) used put14 rfl (by decide) rfl
  have edge8 : Recorded c (event c.base 8 (some (topicSlot c.state c.q,8))) t8 t9 := by
    apply h8.recorded
    change event c.base 8 ((t8.regs.get? .x13).map (fun x => (x + 0#64,8))) = _
    rw [(advance_known _ _ _ _ _ (by decide))]; simp
  have ex9 := branch9 e l9 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex9
  erw [if_neg hu] at ex9
  let t10 := proceed c.base 9 t9
  obtain ⟨h9,l10⟩ := l9.fall (j:=10) e rfl ex9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have r13at10 : t10.regs.get? .x13 = some (topicSlot c.state c.q) := by
    simp (disch := decide) only [t10,t9,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  let t11 := advanceRegister c.base 10 t10 .x14 (c.q.flags)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+8) (word:=c.q.flags) e
    (.Regidx 13) (.Regidx 14) 8 .x14 id rfl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩ (aligned_offset _ 8 aligned (by decide)) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans r13at10)) flags put14 rfl (by decide) rfl
  have edge10 : Recorded c (event c.base 10 (some (topicSlot c.state c.q+8,8))) t10 t11 := by
    apply h10.recorded
    change event c.base 10 ((t10.regs.get? .x13).map (fun x => (x + 8#64,8))) = _
    rw [r13at10]; rfl
  let m11 := prepared c.base 11 t11
  have lhs11 := (reg14 m11 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex11 := ShellSize.RISCV64.execute_andi m11 _ (.Regidx 14) (.Regidx 14) 2 _ lhs11 (put14 m11 _)
  let t12 := advanceRegister c.base 11 t11 .x14 (c.q.flags &&& 2#64)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x14 (c.q.flags &&& 2#64) rfl (by decide) rfl ex11
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  have ex12 := branch12 e l12 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex12
  erw [if_neg hf] at ex12
  let t13 := proceed c.base 12 t12
  obtain ⟨h12,l13⟩ := l12.fall (j:=13) e rfl ex12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  refine ⟨t13,?_,l13,rfl,?_,?_,?_⟩
  case refine_2 => simpa (disch := decide) only [t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,t0,advance_other,redirected,proceeded] using e.stackPtr
  case refine_3 => simpa (disch := decide) only [t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,t0,advance_other,redirected,proceeded] using e.returnPtr
  case refine_4 => simp (disch := decide) only [controls,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,t0,advance_other,redirected,proceeded]
  exact edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (.done _)))))))))))))

end Libp2p.ScoreDelivery.RISCV64
