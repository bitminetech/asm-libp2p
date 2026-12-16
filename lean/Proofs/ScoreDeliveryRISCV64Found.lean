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


def Ready (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 28 ∧ t.mem = s.mem ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x1 = some c.caller ∧ controls t = controls s ∧
  t.regs.get? .x16 = some (topicSlot c.state c.q) ∧ t.regs.get? .x10 = some (cell c.state c.q) ∧
  t.regs.get? .x12 = some c.q.first ∧ t.regs.get? .x13 = some (c.q.membership &&& 2)

theorem found (e : Boundary c p s) (he : enabled c.q) (hu : occupied c.q) (hf : configured c.q) :
    ∃ u, Segment c.base c.caller s (visits c) u ∧ Ready c p s u := by
  simp only [visits,route,if_pos he,if_pos hu,if_pos hf]
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨peer,topic,one,scoring,start,topics,matrix,used,flags,member,_⟩ := e.inputs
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
  erw [if_pos hf] at ex12
  let t13 := redirect c.base 12 15 t12
  obtain ⟨h12,l13⟩ := l12.taken (j:=15) e ex12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  have r11at13 : t13.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected]
    exact e.inputPtr
  have mat : t13.regs.get? .x13 = some (topicSlot c.state c.q) := by
    simp (disch := decide) only [t13,t12,t11,advance_other,redirected]
    exact r13at10
  let tm := advanceRegister c.base 15 t13 .x16 (topicSlot c.state c.q)
  have move := Observed.RISCV64.execute_addi (prepared c.base 15 t13) _ (.Regidx 13) (.Regidx 16) 0 _
    (reg13 _ _ ((prepare_read (by decide)).trans mat)) (put16 _ _)
  rw [show sign_extend (m:=64) (0 : BitVec 12) = 0#64 by rfl,BitVec.add_zero] at move
  obtain ⟨h15,lm⟩ := l13.writeReg (j:=16) e .x16 (topicSlot c.state c.q) rfl (by decide) rfl move
  have edge15 : Recorded c (event c.base 15) t13 tm := h15.recorded rfl
  have arg : tm.regs.get? .x11 = some c.input :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r11at13
  let t14 := advanceRegister c.base 16 tm .x13 (word c.q.peer)
  obtain ⟨h16,l14⟩ := lm.load (j:=17) (ptr:=c.input) (a:=c.input) (word:=word c.q.peer) e
    (.Regidx 11) (.Regidx 13) 0 .x13 id rfl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩ e.inputAligned (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans arg)) peer put13 rfl (by decide) rfl
  have edge16 : Recorded c (event c.base 16 (some (c.input,8))) tm t14 := by
    apply h16.recorded
    change event c.base 16 ((tm.regs.get? .x11).map (fun x => (x + 0#64,8))) = _
    rw [arg]; simp
  have r10at14 : t14.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t14,tm,t13,t12,t11,t10,t9,t8,advance_other,proceeded,redirected]
    exact r10at7
  let t15 := advanceRegister c.base 17 t14 .x14 (word c.q.topics)
  obtain ⟨h17,l15⟩ := l14.load (j:=18) (ptr:=c.state) (a:=c.state+1352) (word:=word c.q.topics) e
    (.Regidx 10) (.Regidx 14) 1352 .x14 id rfl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩ (aligned_offset _ 1352 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at14)) topics put14 rfl (by decide) rfl
  have edge17 : Recorded c (event c.base 17 (some (c.state+1352,8))) t14 t15 := by
    apply h17.recorded
    change event c.base 17 ((t14.regs.get? .x10).map (fun x => (x + 1352#64,8))) = _
    rw [r10at14]; rfl
  let m18 := prepared c.base 18 t15
  have r13at15 : t15.regs.get? .x13 = some (word c.q.peer) := by
    simp (disch := decide) only [t15,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs18 := (reg13 m18 _ ((prepare_read (by decide)).trans r13at15))
  have ex18 := ShellSize.RISCV64.execute_multiply m18 (.Regidx 13) (.Regidx 14) (.Regidx 13) _ _ _ lhs18 (reg14 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put13 m18 _)
  let t16 := advanceRegister c.base 18 t15 .x13 (word c.q.peer * word c.q.topics)
  obtain ⟨h18,l16⟩ := l15.writeReg (j:=19) e .x13 (word c.q.peer * word c.q.topics) rfl (by decide) rfl ex18
  have edge18 : Recorded c (event c.base 18) t15 t16 := h18.recorded rfl
  let m19 := prepared c.base 19 t16
  have lhs19 := (reg13 m19 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have r12at16 : t16.regs.get? .x12 = some (word c.q.topic) := by
    simp (disch := decide) only [t16,t15,t14,tm,t13,t12,t11,t10,t9,t8,t7,t6,advance_other,proceeded,redirected]
    exact r12at5
  have ex19 := ShellSize.RISCV64.execute_add m19 (.Regidx 13) (.Regidx 12) (.Regidx 12) _ _ _ lhs19 (reg12 _ _ ((prepare_read (by decide)).trans r12at16)) (put12 m19 _)
  let t17 := advanceRegister c.base 19 t16 .x12 (word c.q.peer * word c.q.topics + word c.q.topic)
  obtain ⟨h19,l17⟩ := l16.writeReg (j:=20) e .x12 (word c.q.peer * word c.q.topics + word c.q.topic) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t16 t17 := h19.recorded rfl
  have r10at17 : t17.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t17,t16,t15,advance_other,proceeded,redirected]
    exact r10at14
  let t18 := advanceRegister c.base 20 t17 .x13 (word c.q.matrix)
  obtain ⟨h20,l18⟩ := l17.load (j:=21) (ptr:=c.state) (a:=c.state+1360) (word:=word c.q.matrix) e
    (.Regidx 10) (.Regidx 13) 1360 .x13 id rfl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩ (aligned_offset _ 1360 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at17)) matrix put13 rfl (by decide) rfl
  have edge20 : Recorded c (event c.base 20 (some (c.state+1360,8))) t17 t18 := by
    apply h20.recorded
    change event c.base 20 ((t17.regs.get? .x10).map (fun x => (x + 1360#64,8))) = _
    rw [r10at17]; rfl
  let m21 := prepared c.base 21 t18
  have ex21 := Observed.RISCV64.execute_addi m21 _ (.Regidx 0) (.Regidx 14) 64 0 rfl (put14 m21 _)
  let t19 := advanceRegister c.base 21 t18 .x14 (64#64)
  obtain ⟨h21,l19⟩ := l18.writeReg (j:=22) e .x14 (64#64) rfl (by decide) rfl ex21
  have edge21 : Recorded c (event c.base 21) t18 t19 := h21.recorded rfl
  let m22 := prepared c.base 22 t19
  have r12at19 : t19.regs.get? .x12 = some (word c.q.peer * word c.q.topics + word c.q.topic) := by
    simp (disch := decide) only [t19,t18,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs22 := (reg12 m22 _ ((prepare_read (by decide)).trans r12at19))
  have ex22 := ShellSize.RISCV64.execute_multiply m22 (.Regidx 12) (.Regidx 14) (.Regidx 14) _ _ _ lhs22 (reg14 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put14 m22 _)
  let t20 := advanceRegister c.base 22 t19 .x14 ((word c.q.peer * word c.q.topics + word c.q.topic) * 64)
  obtain ⟨h22,l20⟩ := l19.writeReg (j:=23) e .x14 ((word c.q.peer * word c.q.topics + word c.q.topic) * 64) rfl (by decide) rfl ex22
  have edge22 : Recorded c (event c.base 22) t19 t20 := h22.recorded rfl
  let m23 := prepared c.base 23 t20
  have lhs23 := (reg14 m23 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have r13at20 : t20.regs.get? .x13 = some (word c.q.matrix) := by
    simp (disch := decide) only [t20,t19,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex23 := ShellSize.RISCV64.execute_add m23 (.Regidx 14) (.Regidx 13) (.Regidx 13) _ _ _ lhs23 (reg13 _ _ ((prepare_read (by decide)).trans r13at20)) (put13 m23 _)
  let t21 := advanceRegister c.base 23 t20 .x13 ((word c.q.peer * word c.q.topics + word c.q.topic) * 64 + word c.q.matrix)
  obtain ⟨h23,l21⟩ := l20.writeReg (j:=24) e .x13 ((word c.q.peer * word c.q.topics + word c.q.topic) * 64 + word c.q.matrix) rfl (by decide) rfl ex23
  have edge23 : Recorded c (event c.base 23) t20 t21 := h23.recorded rfl
  let m24 := prepared c.base 24 t21
  have r10at21 : t21.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t21,t20,t19,t18,advance_other,proceeded,redirected]
    exact r10at17
  have lhs24 := (reg10 m24 _ ((prepare_read (by decide)).trans r10at21))
  have ex24 := ShellSize.RISCV64.execute_add m24 (.Regidx 10) (.Regidx 13) (.Regidx 10) _ _ _ lhs24 (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put10 m24 _)
  let t22 := advanceRegister c.base 24 t21 .x10 (c.state + ((word c.q.peer * word c.q.topics + word c.q.topic) * 64 + word c.q.matrix))
  obtain ⟨h24,l22⟩ := l21.writeReg (j:=25) e .x10 (c.state + ((word c.q.peer * word c.q.topics + word c.q.topic) * 64 + word c.q.matrix)) rfl (by decide) rfl ex24
  have edge24 : Recorded c (event c.base 24) t21 t22 := h24.recorded rfl
  have ptr25 : t22.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [t22,t21,t20,t19,t18,t17,t16,t15,t14,tm,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,t0,advance_other,advance_known,redirected,proceeded,controls] <;> exact e.inputPtr
  have ok25 : c.readable (c.input+16) 8 := ⟨rfl,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))⟩
  let t23 := advanceRegister c.base 25 t22 .x12 (c.q.first)
  obtain ⟨h25,l23⟩ := l22.load (j:=26) (ptr:=c.input) (a:=c.input+16) (word:=c.q.first) e
    (.Regidx 11) (.Regidx 12) 16 .x12 id rfl ok25 (e.aligned _ ok25) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr25)) one put12 rfl (by decide) rfl
  have edge25 : Recorded c (event c.base 25 (some (c.input+16,8))) t22 t23 := by
    apply h25.recorded
    change event c.base 25 ((t22.regs.get? .x11).map (fun x => (x + 16#64,8))) = _
    rw [ptr25]; rfl
  have ptr26 : t23.regs.get? .x10 = some (cell c.state c.q) := by
    simp (disch := decide) only [t23,t22,t21,t20,t19,t18,t17,t16,t15,t14,tm,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,t0,advance_other,advance_known,redirected,proceeded,controls] <;> rfl
  have ok26 : c.readable (cell c.state c.q) 8 := ⟨rfl,(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))⟩
  let t24 := advanceRegister c.base 26 t23 .x13 (c.q.membership)
  obtain ⟨h26,l24⟩ := l23.load (j:=27) (ptr:=cell c.state c.q) (a:=cell c.state c.q) (word:=c.q.membership) e
    (.Regidx 10) (.Regidx 13) 0 .x13 id rfl ok26 (e.aligned _ ok26) (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans ptr26)) member put13 rfl (by decide) rfl
  have edge26 : Recorded c (event c.base 26 (some (cell c.state c.q,8))) t23 t24 := by
    apply h26.recorded
    change event c.base 26 ((t23.regs.get? .x10).map (fun x => (x + 0#64,8))) = _
    rw [ptr26]; simp
  let m27 := prepared c.base 27 t24
  have ex27 := ShellSize.RISCV64.execute_andi m27 _ (.Regidx 13) (.Regidx 13) 2 _
    (reg13 m27 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put13 m27 _)
  let t25 := advanceRegister c.base 27 t24 .x13 (c.q.membership &&& 2#64)
  obtain ⟨h27,l25⟩ := l24.writeReg (j:=28) e .x13 (c.q.membership &&& 2#64) rfl (by decide) rfl ex27
  have edge27 : Recorded c (event c.base 27) t24 t25 := h27.recorded rfl
  refine ⟨t25,?_,l25,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge15 (edge16 (edge17 (edge18 (edge19 (edge20 (edge21 (edge22 (edge23 (edge24 (edge25 (edge26 (edge27 (.done _))))))))))))))))))))))))))
  all_goals simp (disch := decide) only [t25,t24,t23,t22,t21,t20,t19,t18,t17,t16,t15,t14,tm,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,t0,advance_other,advance_known,redirected,proceeded,controls] <;> first | exact e.stackPtr | exact e.returnPtr | rfl

end Libp2p.ScoreDelivery.RISCV64
