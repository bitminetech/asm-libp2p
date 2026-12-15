import Proofs.ConnProposeMuxerRISCV64Ready
import Proofs.BehaviourPenaltyRISCV64Retire
noncomputable section
namespace Libp2p.ConnProposeMuxer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem prefix01 (e : Boundary c p s) (hf : fits c.q) (hy : ¬yamux c.q) (hm : mplex c.q) :
    ∃ u, Segment c.base c.caller s ([event c.base 0 (some (c.state+152,8)), event c.base 1, event c.base 2] ++ select c ++ prepare c) u ∧
      Loop c p s u (booked c p s) 0 := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨used,flags,mux,_⟩ := e.inputs
  have lim := e.valid.capacity
  have cap : (734#64).toNat < (word c.q.used).toNat ↔ ¬fits c.q := by
    simp [fits,word,Nat.mod_eq_of_lt (show c.q.used < 2^64 by omega)]
  have choice : sent c.q ||| 128#64 = updated c.q := by simp [updated,hy]
  have srcEq : c.actions+40#64 = c.src := by simp [Call.src,source,hm]
  let t1 := advanceRegister c.base 0 t0 .x15 (word c.q.used)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.state) (a:=c.state+152) (word:=word c.q.used) e
    (.Regidx 10) (.Regidx 15) 152 .x15 id rfl (.inl ⟨rfl,.inl (.inr rfl)⟩) (aligned_offset _ 152 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans e.statePtr)) used put15 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.state+152,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x10).map (fun x => (x + 152#64,8))) = _
    rw [e.statePtr]; rfl
  let m1 := prepared c.base 1 t1
  have ex1 := Observed.RISCV64.execute_addi m1 _ (.Regidx 0) (.Regidx 13) 734 0 rfl (put13 m1 _)
  let t2 := advanceRegister c.base 1 t1 .x13 (734#64)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x13 (734#64) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  have r15at2 : t2.regs.get? .x15 = some (word c.q.used) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex2 := branch2 e l2 (advance_known _ _ _ _ _ (by decide)) r15at2
  dsimp only at ex2
  erw [if_neg (mt cap.mp (not_not_intro hf))] at ex2
  let t3 := proceed c.base 2 t2
  obtain ⟨h2,l3⟩ := l2.fall (j:=3) e rfl ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.statePtr
  let t4 := advanceRegister c.base 3 t3 .x16 (c.q.flags)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.state) (a:=c.state+8) (word:=c.q.flags) e
    (.Regidx 10) (.Regidx 16) 8 .x16 id rfl (.inl ⟨rfl,.inl (.inl rfl)⟩) (aligned_offset _ 8 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at3)) flags put16 rfl (by decide) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.state+8,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [r10at3]; rfl
  let m4 := prepared c.base 4 t4
  have lhs4 := (reg16 m4 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex4 := BehaviourPenalty.RISCV64.execute_ori m4 _ (.Regidx 16) (.Regidx 16) 16 _ lhs4 (put16 m4 _)
  let t5 := advanceRegister c.base 4 t4 .x16 (sent c.q)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x16 (sent c.q) rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  have r12at5 : t5.regs.get? .x12 = some (c.input) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.inputPtr
  let t6 := advanceRegister c.base 5 t5 .x17 (c.q.muxers)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.input) (a:=c.input) (word:=c.q.muxers) e
    (.Regidx 12) (.Regidx 17) 0 .x17 id rfl (.inl ⟨rfl,.inr rfl⟩) e.inputAligned (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans r12at5)) mux put17 rfl (by decide) rfl
  have edge5 : Recorded c (event c.base 5 (some (c.input,8))) t5 t6 := by
    apply h5.recorded
    change event c.base 5 ((t5.regs.get? .x12).map (fun x => (x + 0#64,8))) = _
    rw [r12at5]; simp
  let m6 := prepared c.base 6 t6
  have lhs6 := (reg17 m6 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex6 := ShellSize.RISCV64.execute_andi m6 _ (.Regidx 17) (.Regidx 17) 1 _ lhs6 (put17 m6 _)
  let t7 := advanceRegister c.base 6 t6 .x17 (c.q.muxers &&& 1#64)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x17 (c.q.muxers &&& 1#64) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  have ex7 := branch7 e l7 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex7
  erw [if_pos (Classical.byContradiction hy : c.q.muxers &&& 1 = 0)] at ex7
  let t8 := proceed c.base 7 t7
  obtain ⟨h7,l8⟩ := l7.fall (j:=8) e rfl ex7
  have edge7 : Recorded c (event c.base 7) t7 t8 := h7.recorded rfl
  let m8 := prepared c.base 8 t8
  have r16at8 : t8.regs.get? .x16 = some (sent c.q) := by
    simp (disch := decide) only [t8,t7,t6,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs8 := (reg16 m8 _ ((prepare_read (by decide)).trans r16at8))
  have ex8 := BehaviourPenalty.RISCV64.execute_ori m8 _ (.Regidx 16) (.Regidx 16) 128 _ lhs8 (put16 m8 _)
  let t9 := advanceRegister c.base 8 t8 .x16 (sent c.q ||| 128#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x16 (sent c.q ||| 128#64) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  let m9 := prepared c.base 9 t9
  have r16at9 : t9.regs.get? .x16 = some (sent c.q ||| 128#64) := advance_known _ _ _ _ _ (by decide)
  have lhs9 := (reg16 m9 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  rw [choice] at lhs9 r16at9
  have ex9 := ShellSize.RISCV64.execute_andi m9 _ (.Regidx 16) (.Regidx 17) 128 _ lhs9 (put17 m9 _)
  let t10 := advanceRegister c.base 9 t9 .x17 (updated c.q &&& 128#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x17 (updated c.q &&& 128#64) rfl (by decide) rfl ex9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have ex10 := branch10 e l10 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex10
  erw [if_neg hm] at ex10
  let t11 := proceed c.base 10 t10
  obtain ⟨h10,l11⟩ := l10.fall (j:=11) e rfl ex10
  have edge10 : Recorded c (event c.base 10) t10 t11 := h10.recorded rfl
  let m11 := prepared c.base 11 t11
  have r11at11 : t11.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.actionPtr
  have lhs11 := (reg11 m11 _ ((prepare_read (by decide)).trans r11at11))
  have ex11 := Observed.RISCV64.execute_addi m11 _ (.Regidx 11) (.Regidx 11) 40 _ lhs11 (put11 m11 _)
  let t12 := advanceRegister c.base 11 t11 .x11 (c.actions+40#64)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x11 (c.actions+40#64) rfl (by decide) rfl ex11
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  have r10at12 : t12.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t12,t11,t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact r10at3
  have r16at12 : t12.regs.get? .x16 = some (updated c.q) := by
    simp (disch := decide) only [t12,t11,t10,advance_other,proceeded,redirected,store_other]
    exact r16at9
  let t13 := storeAdvanced p c.base 12 t12 (c.state+8) (updated c.q)
  obtain ⟨h12,l13⟩ := l12.store (j:=13) (ptr:=c.state) (a:=c.state+8) (word:=updated c.q) e
    (.Regidx 16) (.Regidx 10) 8 rfl (.inl rfl) (aligned_offset _ 8 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at12)) (reg16 _ _ ((prepare_read (by decide)).trans r16at12)) rfl
  have edge12 : Recorded c (event c.base 12 (some (c.state+8,8))) t12 t13 := by
    apply h12.recorded
    change event c.base 12 ((t12.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [r10at12]; rfl
  let m13 := prepared c.base 13 t13
  have r15at13 : t13.regs.get? .x15 = some (word c.q.used) := by
    simp (disch := decide) only [t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded,redirected,store_other]
    exact r15at2
  have lhs13 := (reg15 m13 _ ((prepare_read (by decide)).trans r15at13))
  have ex13 := Observed.RISCV64.execute_addi m13 _ (.Regidx 15) (.Regidx 17) 34 _ lhs13 (put17 m13 _)
  rw [show word c.q.used + sign_extend (m := 64) (34 : BitVec 12) = word (c.q.used+34) by unfold word;rw [BitVec.ofNat_add];rfl] at ex13
  let t14 := advanceRegister c.base 13 t13 .x17 (word (c.q.used+34))
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x17 (word (c.q.used+34)) rfl (by decide) rfl ex13
  have edge13 : Recorded c (event c.base 13) t13 t14 := h13.recorded rfl
  have r10at14 : t14.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t14,t13,advance_other,proceeded,redirected,store_other]
    exact r10at12
  let t15 := storeAdvanced p c.base 14 t14 (c.state+152) (word (c.q.used+34))
  obtain ⟨h14,l15⟩ := l14.store (j:=15) (ptr:=c.state) (a:=c.state+152) (word:=word (c.q.used+34)) e
    (.Regidx 17) (.Regidx 10) 152 rfl (.inr rfl) (aligned_offset _ 152 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at14)) (reg17 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  have mem := storeEq (t:=t14) (m:=storeWord p s (c.state+8) (updated c.q)) rfl (c.state+152) (word (c.q.used+34)) p
  have edge14 : Recorded c (event c.base 14 (some (c.state+152,8))) t14 t15 := by
    apply h14.recorded
    change event c.base 14 ((t14.regs.get? .x10).map (fun x => (x + 152#64,8))) = _
    rw [r10at14]; rfl
  let m15 := prepared c.base 15 t15
  have r10at15 : t15.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t15,advance_other,proceeded,redirected,store_other]
    exact r10at14
  have lhs15 := (reg10 m15 _ ((prepare_read (by decide)).trans r10at15))
  have ex15 := Observed.RISCV64.execute_addi m15 _ (.Regidx 10) (.Regidx 14) 160 _ lhs15 (put14 m15 _)
  let t16 := advanceRegister c.base 15 t15 .x14 (c.state+160#64)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x14 (c.state+160#64) rfl (by decide) rfl ex15
  have edge15 : Recorded c (event c.base 15) t15 t16 := h15.recorded rfl
  let m16 := prepared c.base 16 t16
  have lhs16 := (reg14 m16 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have r15at16 : t16.regs.get? .x15 = some (word c.q.used) := by
    simp (disch := decide) only [t16,t15,t14,advance_other,proceeded,redirected,store_other]
    exact r15at13
  have ex16 := Observed.RISCV64.execute_add m16 _ (.Regidx 15) (.Regidx 14) (.Regidx 15) _ _ lhs16 (reg15 _ _ ((prepare_read (by decide)).trans r15at16)) (put15 m16 _)
  let t17 := advanceRegister c.base 16 t16 .x15 (c.dst)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x15 (c.dst) rfl (by decide) rfl ex16
  have edge16 : Recorded c (event c.base 16) t16 t17 := h16.recorded rfl
  let m17 := prepared c.base 17 t17
  have ex17 := Observed.RISCV64.execute_addi m17 _ (.Regidx 0) (.Regidx 13) 34 0 rfl (put13 m17 _)
  let t18 := advanceRegister c.base 17 t17 .x13 (word 34)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x13 (word 34) rfl (by decide) rfl ex17
  have edge17 : Recorded c (event c.base 17) t17 t18 := h17.recorded rfl
  let m18 := prepared c.base 18 t18
  have ex18 := Observed.RISCV64.execute_addi m18 _ (.Regidx 0) (.Regidx 12) 0 0 rfl (put12 m18 _)
  let t19 := advanceRegister c.base 18 t18 .x12 (word 0)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x12 (word 0) rfl (by decide) rfl ex18
  have edge18 : Recorded c (event c.base 18) t18 t19 := h18.recorded rfl
  have r11at19 : t19.regs.get? .x11 = some (c.actions+40#64) := by
    simp (disch := decide) only [t19,t18,t17,t16,t15,t14,t13,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r13at19 : t19.regs.get? .x13 = some (word 34) := by
    simp (disch := decide) only [t19,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r15at19 : t19.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t19,t18,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  rw [srcEq] at r11at19
  refine ⟨t19,?_,l19,mem,altered e,r11at19,advance_known _ _ _ _ _ (by decide),r13at19,r15at19⟩
  simp only [select,hy,hm,if_true,if_false]
  exact edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (.done _)))))))))))))))))))

end Libp2p.ConnProposeMuxer.RISCV64
