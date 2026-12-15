import Proofs.OnConnectedRISCV64Ready
import Proofs.OnConnectedGeometry
import Proofs.BehaviourPenaltyRISCV64Retire
noncomputable section
namespace Libp2p.OnConnected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem beginCopy (e : Boundary c p s) (hi : inTable c.q) (hd : dialing c.q) (ht : tcp c.q) (hf : fits c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.input+16,8)), event c.base 1, event c.base 2, event c.base 3 (some (c.state+1304,8)), event c.base 4, event c.base 5, event c.base 6, event c.base 7 (some (c.state+1296,8)), event c.base 8, event c.base 9, event c.base 10 (some (c.slot,8)), event c.base 11, event c.base 12, event c.base 13, event c.base 14, event c.base 15, event c.base 16 (some (c.slot+8,8)), event c.base 17, event c.base 18, event c.base 19 (some (c.slot+152,8)), event c.base 20, event c.base 21, event c.base 22, event c.base 23, event c.base 24 (some (c.slot,8)), event c.base 25, event c.base 26 (some (c.slot+8,8)), event c.base 27, event c.base 28 (some (c.slot+152,8)), event c.base 29 (some (c.slot+1624,8)), event c.base 30, event c.base 31, event c.base 32, event c.base 33] u ∧
      Loop c p s u (booked c p s) 0 := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨handle,count,start,fields,_⟩ := e.inputs
  obtain ⟨header,flags,used⟩ := fields hi
  have aligned : c.slot.toNat % 8 = 0 := by
    unfold Call.slot record
    rw [loc]
    apply aligned_offset _ _ e.stateAligned
    have al := e.valid.geometry.aligned
    unfold slotOffset
    omega
  have lim := e.valid.capacity
  have cap : (740#64).toNat < (word c.q.used).toNat ↔ ¬fits c.q := by
    simp [fits,word,Nat.mod_eq_of_lt (show c.q.used < 2^64 by omega)]
  have f : commit c.q := ⟨⟨hi,hd,ht⟩,hf⟩
  let t1 := advanceRegister c.base 0 t0 .x14 (c.q.handle)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.input) (a:=c.input+16) (word:=c.q.handle) e
    (.Regidx 12) (.Regidx 14) 16 .x14 id rfl (.inl ⟨rfl,.inl rfl⟩) (aligned_offset _ 16 e.inputAligned (by decide)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans e.inputPtr)) handle put14 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.input+16,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x12).map (fun x => (x + 16#64,8))) = _
    rw [e.inputPtr]; rfl
  let m1 := prepared c.base 1 t1
  have lhs1 := (reg14 m1 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex1 := Slot.RISCV64.execute_slli m1 _ (.Regidx 14) (.Regidx 15) _ lhs1 (put15 m1 _)
  let t2 := advanceRegister c.base 1 t1 .x15 (c.q.handle <<< 32)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x15 (c.q.handle <<< 32) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  let m2 := prepared c.base 2 t2
  have lhs2 := (reg15 m2 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex2 := Slot.RISCV64.execute_srli m2 _ (.Regidx 15) (.Regidx 15) _ lhs2 (put15 m2 _)
  simp only [Slot.RISCV64.high_shift_low] at ex2
  let t3 := advanceRegister c.base 2 t2 .x15 (index c.q)
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=3) e .x15 (index c.q) rfl (by decide) rfl ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.statePtr
  let t4 := advanceRegister c.base 3 t3 .x16 (word c.q.geom.count)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.state) (a:=c.state+1304) (word:=word c.q.geom.count) e
    (.Regidx 10) (.Regidx 16) 1304 .x16 id rfl (.inl ⟨rfl,.inr (.inl rfl)⟩) (aligned_offset _ 1304 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at3)) count put16 rfl (by decide) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.state+1304,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x10).map (fun x => (x + 1304#64,8))) = _
    rw [r10at3]; rfl
  have r15at4 : t4.regs.get? .x15 = some (index c.q) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex4 := branch4 e l4 r15at4 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex4
  erw [if_pos hi] at ex4
  let t5 := proceed c.base 4 t4
  obtain ⟨h4,l5⟩ := l4.fall (j:=5) e rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  let m5 := prepared c.base 5 t5
  have ex5 := Observed.RISCV64.execute_addi m5 _ (.Regidx 0) (.Regidx 16) 1680 0 rfl (put16 m5 _)
  let t6 := advanceRegister c.base 5 t5 .x16 (1680#64)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x16 (1680#64) rfl (by decide) rfl ex5
  have edge5 : Recorded c (event c.base 5) t5 t6 := h5.recorded rfl
  let m6 := prepared c.base 6 t6
  have r15at6 : t6.regs.get? .x15 = some (index c.q) := by
    simp (disch := decide) only [t6,t5,advance_other,proceeded,redirected,store_other]
    exact r15at4
  have lhs6 := (reg15 m6 _ ((prepare_read (by decide)).trans r15at6))
  have ex6 := ShellSize.RISCV64.execute_multiply m6 (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _ lhs6 (reg16 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put15 m6 _)
  let t7 := advanceRegister c.base 6 t6 .x15 (index c.q * 1680#64)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x15 (index c.q * 1680#64) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  have r10at7 : t7.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact r10at3
  let t8 := advanceRegister c.base 7 t7 .x16 (word c.q.geom.start)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.state) (a:=c.state+1296) (word:=word c.q.geom.start) e
    (.Regidx 10) (.Regidx 16) 1296 .x16 id rfl (.inl ⟨rfl,.inr (.inr (.inl rfl))⟩) (aligned_offset _ 1296 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at7)) start put16 rfl (by decide) rfl
  have edge7 : Recorded c (event c.base 7 (some (c.state+1296,8))) t7 t8 := by
    apply h7.recorded
    change event c.base 7 ((t7.regs.get? .x10).map (fun x => (x + 1296#64,8))) = _
    rw [r10at7]; rfl
  let m8 := prepared c.base 8 t8
  have r15at8 : t8.regs.get? .x15 = some (index c.q * 1680#64) := by
    simp (disch := decide) only [t8,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs8 := (reg15 m8 _ ((prepare_read (by decide)).trans r15at8))
  have ex8 := ShellSize.RISCV64.execute_add m8 (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _ lhs8 (reg16 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put15 m8 _)
  let t9 := advanceRegister c.base 8 t8 .x15 (offset c.q)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x15 (offset c.q) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  let m9 := prepared c.base 9 t9
  have r10at9 : t9.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t9,t8,advance_other,proceeded,redirected,store_other]
    exact r10at7
  have lhs9 := (reg10 m9 _ ((prepare_read (by decide)).trans r10at9))
  have ex9 := ShellSize.RISCV64.execute_add m9 (.Regidx 10) (.Regidx 15) (.Regidx 10) _ _ _ lhs9 (reg15 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put10 m9 _)
  let t10 := advanceRegister c.base 9 t9 .x10 (c.slot)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x10 (c.slot) rfl (by decide) rfl ex9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  let t11 := advanceRegister c.base 10 t10 .x16 (c.q.header)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.slot) (a:=c.slot) (word:=c.q.header) e
    (.Regidx 10) (.Regidx 16) 0 .x16 id rfl (.inl ⟨rfl,.inr (.inr (.inr ⟨hi,.inl rfl⟩))⟩) aligned (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) header put16 rfl (by decide) rfl
  have edge10 : Recorded c (event c.base 10 (some (c.slot,8))) t10 t11 := by
    apply h10.recorded
    change event c.base 10 ((t10.regs.get? .x10).map (fun x => (x + 0#64,8))) = _
    rw [(advance_known _ _ _ _ _ (by decide))]; simp
  let m11 := prepared c.base 11 t11
  have r14at11 : t11.regs.get? .x14 = some (c.q.handle) := by
    simp (disch := decide) only [t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs11 := (reg14 m11 _ ((prepare_read (by decide)).trans r14at11))
  have ex11 := Slot.RISCV64.execute_srli m11 _ (.Regidx 14) (.Regidx 14) _ lhs11 (put14 m11 _)
  let t12 := advanceRegister c.base 11 t11 .x14 (Slot.high32 c.q.handle)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x14 (Slot.high32 c.q.handle) rfl (by decide) rfl ex11
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  let m12 := prepared c.base 12 t12
  have ex12 := Observed.RISCV64.execute_addi m12 _ (.Regidx 0) (.Regidx 13) 1 0 rfl (put13 m12 _)
  let t13 := advanceRegister c.base 12 t12 .x13 (1#64)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x13 (1#64) rfl (by decide) rfl ex12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  let m13 := prepared c.base 13 t13
  have lhs13 := (reg13 m13 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex13 := Slot.RISCV64.execute_slli m13 _ (.Regidx 13) (.Regidx 13) _ lhs13 (put13 m13 _)
  let t14 := advanceRegister c.base 13 t13 .x13 (4294967296#64)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x13 (4294967296#64) rfl (by decide) rfl ex13
  have edge13 : Recorded c (event c.base 13) t13 t14 := h13.recorded rfl
  let m14 := prepared c.base 14 t14
  have r14at14 : t14.regs.get? .x14 = some (Slot.high32 c.q.handle) := by
    simp (disch := decide) only [t14,t13,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs14 := (reg14 m14 _ ((prepare_read (by decide)).trans r14at14))
  have ex14 := Room.RISCV64.execute_or m14 _ (.Regidx 14) (.Regidx 13) (.Regidx 14) _ _ lhs14 (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put14 m14 _)
  let t15 := advanceRegister c.base 14 t14 .x14 (Slot.high32 c.q.handle ||| 4294967296#64)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x14 (Slot.high32 c.q.handle ||| 4294967296#64) rfl (by decide) rfl ex14
  have edge14 : Recorded c (event c.base 14) t14 t15 := h14.recorded rfl
  have r16at15 : t15.regs.get? .x16 = some (c.q.header) := by
    simp (disch := decide) only [t15,t14,t13,t12,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex15 := branch15 e l15 r16at15 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex15
  erw [if_pos hd] at ex15
  let t16 := proceed c.base 15 t15
  obtain ⟨h15,l16⟩ := l15.fall (j:=16) e rfl ex15
  have edge15 : Recorded c (event c.base 15) t15 t16 := h15.recorded rfl
  have r10at16 : t16.regs.get? .x10 = some (c.slot) := by
    simp (disch := decide) only [t16,t15,t14,t13,t12,t11,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let t17 := advanceRegister c.base 16 t16 .x17 (c.q.flags)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.slot) (a:=c.slot+8) (word:=c.q.flags) e
    (.Regidx 10) (.Regidx 17) 8 .x17 id rfl (.inl ⟨rfl,.inr (.inr (.inr ⟨hi,.inr (.inl rfl)⟩))⟩) (aligned_offset _ 8 aligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at16)) flags put17 rfl (by decide) rfl
  have edge16 : Recorded c (event c.base 16 (some (c.slot+8,8))) t16 t17 := by
    apply h16.recorded
    change event c.base 16 ((t16.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [r10at16]; rfl
  let m17 := prepared c.base 17 t17
  have lhs17 := (reg17 m17 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex17 := ShellSize.RISCV64.execute_andi m17 _ (.Regidx 17) (.Regidx 14) 1024 _ lhs17 (put14 m17 _)
  let t18 := advanceRegister c.base 17 t17 .x14 (c.q.flags &&& 1024#64)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x14 (c.q.flags &&& 1024#64) rfl (by decide) rfl ex17
  have edge17 : Recorded c (event c.base 17) t17 t18 := h17.recorded rfl
  have ex18 := branch18 e l18 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex18
  erw [if_pos ht] at ex18
  let t19 := proceed c.base 18 t18
  obtain ⟨h18,l19⟩ := l18.fall (j:=19) e rfl ex18
  have edge18 : Recorded c (event c.base 18) t18 t19 := h18.recorded rfl
  have r10at19 : t19.regs.get? .x10 = some (c.slot) := by
    simp (disch := decide) only [t19,t18,t17,advance_other,proceeded,redirected,store_other]
    exact r10at16
  let t20 := advanceRegister c.base 19 t19 .x15 (word c.q.used)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.slot) (a:=c.slot+152) (word:=word c.q.used) e
    (.Regidx 10) (.Regidx 15) 152 .x15 id rfl (.inl ⟨rfl,.inr (.inr (.inr ⟨hi,.inr (.inr (.inl rfl))⟩))⟩) (aligned_offset _ 152 aligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at19)) used put15 rfl (by decide) rfl
  have edge19 : Recorded c (event c.base 19 (some (c.slot+152,8))) t19 t20 := by
    apply h19.recorded
    change event c.base 19 ((t19.regs.get? .x10).map (fun x => (x + 152#64,8))) = _
    rw [r10at19]; rfl
  let m20 := prepared c.base 20 t20
  have ex20 := Observed.RISCV64.execute_addi m20 _ (.Regidx 0) (.Regidx 14) 740 0 rfl (put14 m20 _)
  let t21 := advanceRegister c.base 20 t20 .x14 (740#64)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x14 (740#64) rfl (by decide) rfl ex20
  have edge20 : Recorded c (event c.base 20) t20 t21 := h20.recorded rfl
  have r15at21 : t21.regs.get? .x15 = some (word c.q.used) := by
    simp (disch := decide) only [t21,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex21 := branch21 e l21 (advance_known _ _ _ _ _ (by decide)) r15at21
  dsimp only at ex21
  erw [if_neg (mt cap.mp (not_not_intro hf))] at ex21
  let t22 := proceed c.base 21 t21
  obtain ⟨h21,l22⟩ := l21.fall (j:=22) e rfl ex21
  have edge21 : Recorded c (event c.base 21) t21 t22 := h21.recorded rfl
  let m22 := prepared c.base 22 t22
  have r13at22 : t22.regs.get? .x13 = some (4294967296#64) := by
    simp (disch := decide) only [t22,t21,t20,t19,t18,t17,t16,t15,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs22 := (reg13 m22 _ ((prepare_read (by decide)).trans r13at22))
  have ex22 := ShellSize.RISCV64.execute_add m22 (.Regidx 13) (.Regidx 13) (.Regidx 13) _ _ _ lhs22 (reg13 _ _ ((prepare_read (by decide)).trans r13at22)) (put13 m22 _)
  let t23 := advanceRegister c.base 22 t22 .x13 (8589934592#64)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x13 (8589934592#64) rfl (by decide) rfl ex22
  have edge22 : Recorded c (event c.base 22) t22 t23 := h22.recorded rfl
  let m23 := prepared c.base 23 t23
  have r16at23 : t23.regs.get? .x16 = some (c.q.header) := by
    simp (disch := decide) only [t23,t22,t21,t20,t19,t18,t17,t16,advance_other,proceeded,redirected,store_other]
    exact r16at15
  have lhs23 := (reg16 m23 _ ((prepare_read (by decide)).trans r16at23))
  have ex23 := Room.RISCV64.execute_or m23 _ (.Regidx 16) (.Regidx 13) (.Regidx 16) _ _ lhs23 (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put16 m23 _)
  let t24 := advanceRegister c.base 23 t23 .x16 (security c.q)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x16 (security c.q) rfl (by decide) rfl ex23
  have edge23 : Recorded c (event c.base 23) t23 t24 := h23.recorded rfl
  have r10at24 : t24.regs.get? .x10 = some (c.slot) := by
    simp (disch := decide) only [t24,t23,t22,t21,t20,advance_other,proceeded,redirected,store_other]
    exact r10at19
  let t25 := storeAdvanced p c.base 24 t24 (c.slot) (security c.q)
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (ptr:=c.slot) (a:=c.slot) (word:=security c.q) e
    (.Regidx 16) (.Regidx 10) 0 rfl ⟨f,(.inl rfl)⟩ aligned (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans r10at24)) (reg16 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  let a1 := storeWord p s (c.slot) (security c.q)
  have me1 : t25.mem = a1.mem := storeEq (t:=t24) (m:=s) rfl (c.slot) (security c.q) p
  have edge24 : Recorded c (event c.base 24 (some (c.slot,8))) t24 t25 := by
    apply h24.recorded
    change event c.base 24 ((t24.regs.get? .x10).map (fun x => (x + 0#64,8))) = _
    rw [r10at24]; simp
  let m25 := prepared c.base 25 t25
  have r17at25 : t25.regs.get? .x17 = some (c.q.flags) := by
    simp (disch := decide) only [t25,t24,t23,t22,t21,t20,t19,t18,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs25 := (reg17 m25 _ ((prepare_read (by decide)).trans r17at25))
  have ex25 := BehaviourPenalty.RISCV64.execute_ori m25 _ (.Regidx 17) (.Regidx 17) 16 _ lhs25 (put17 m25 _)
  let t26 := advanceRegister c.base 25 t25 .x17 (updated c.q)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x17 (updated c.q) rfl (by decide) rfl ex25
  have edge25 : Recorded c (event c.base 25) t25 t26 := h25.recorded rfl
  have r10at26 : t26.regs.get? .x10 = some (c.slot) := by
    simp (disch := decide) only [t26,t25,advance_other,proceeded,redirected,store_other]
    exact r10at24
  let t27 := storeAdvanced p c.base 26 t26 (c.slot+8) (updated c.q)
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (ptr:=c.slot) (a:=c.slot+8) (word:=updated c.q) e
    (.Regidx 17) (.Regidx 10) 8 rfl ⟨f,(.inr (.inl rfl))⟩ (aligned_offset _ 8 aligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at26)) (reg17 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  let a2 := storeWord p a1 (c.slot+8) (updated c.q)
  have me2 : t27.mem = a2.mem := storeEq (t:=t26) (m:=a1) me1 (c.slot+8) (updated c.q) p
  have edge26 : Recorded c (event c.base 26 (some (c.slot+8,8))) t26 t27 := by
    apply h26.recorded
    change event c.base 26 ((t26.regs.get? .x10).map (fun x => (x + 8#64,8))) = _
    rw [r10at26]; rfl
  let m27 := prepared c.base 27 t27
  have r15at27 : t27.regs.get? .x15 = some (word c.q.used) := by
    simp (disch := decide) only [t27,t26,t25,t24,t23,t22,advance_other,proceeded,redirected,store_other]
    exact r15at21
  have lhs27 := (reg15 m27 _ ((prepare_read (by decide)).trans r15at27))
  have ex27 := Observed.RISCV64.execute_addi m27 _ (.Regidx 15) (.Regidx 17) 28 _ lhs27 (put17 m27 _)
  rw [show word c.q.used + sign_extend (m := 64) (28 : BitVec 12) = word (c.q.used+28) by unfold word;rw [BitVec.ofNat_add];rfl] at ex27
  let t28 := advanceRegister c.base 27 t27 .x17 (word (c.q.used+28))
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x17 (word (c.q.used+28)) rfl (by decide) rfl ex27
  have edge27 : Recorded c (event c.base 27) t27 t28 := h27.recorded rfl
  have r10at28 : t28.regs.get? .x10 = some (c.slot) := by
    simp (disch := decide) only [t28,t27,advance_other,proceeded,redirected,store_other]
    exact r10at26
  let t29 := storeAdvanced p c.base 28 t28 (c.slot+152) (word (c.q.used+28))
  obtain ⟨h28,l29⟩ := l28.store (j:=29) (ptr:=c.slot) (a:=c.slot+152) (word:=word (c.q.used+28)) e
    (.Regidx 17) (.Regidx 10) 152 rfl ⟨f,(.inr (.inr (.inl rfl)))⟩ (aligned_offset _ 152 aligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at28)) (reg17 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) rfl
  let a3 := storeWord p a2 (c.slot+152) (word (c.q.used+28))
  have me3 : t29.mem = a3.mem := storeEq (t:=t28) (m:=a2) me2 (c.slot+152) (word (c.q.used+28)) p
  have edge28 : Recorded c (event c.base 28 (some (c.slot+152,8))) t28 t29 := by
    apply h28.recorded
    change event c.base 28 ((t28.regs.get? .x10).map (fun x => (x + 152#64,8))) = _
    rw [r10at28]; rfl
  have r10at29 : t29.regs.get? .x10 = some (c.slot) := by
    simp (disch := decide) only [t29,advance_other,proceeded,redirected,store_other]
    exact r10at28
  have r17at29 : t29.regs.get? .x17 = some (word (c.q.used+28)) := by
    simp (disch := decide) only [t29,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let t30 := storeAdvanced p c.base 29 t29 (c.slot+1624) (word (c.q.used+28))
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (ptr:=c.slot) (a:=c.slot+1624) (word:=word (c.q.used+28)) e
    (.Regidx 17) (.Regidx 10) 1624 rfl ⟨f,(.inr (.inr (.inr rfl)))⟩ (aligned_offset _ 1624 aligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at29)) (reg17 _ _ ((prepare_read (by decide)).trans r17at29)) rfl
  let a4 := storeWord p a3 (c.slot+1624) (word (c.q.used+28))
  have me4 : t30.mem = a4.mem := storeEq (t:=t29) (m:=a3) me3 (c.slot+1624) (word (c.q.used+28)) p
  have edge29 : Recorded c (event c.base 29 (some (c.slot+1624,8))) t29 t30 := by
    apply h29.recorded
    change event c.base 29 ((t29.regs.get? .x10).map (fun x => (x + 1624#64,8))) = _
    rw [r10at29]; rfl
  let m30 := prepared c.base 30 t30
  have r10at30 : t30.regs.get? .x10 = some (c.slot) := by
    simp (disch := decide) only [t30,advance_other,proceeded,redirected,store_other]
    exact r10at29
  have lhs30 := (reg10 m30 _ ((prepare_read (by decide)).trans r10at30))
  have ex30 := Observed.RISCV64.execute_addi m30 _ (.Regidx 10) (.Regidx 14) 160 _ lhs30 (put14 m30 _)
  let t31 := advanceRegister c.base 30 t30 .x14 (c.slot+160#64)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x14 (c.slot+160#64) rfl (by decide) rfl ex30
  have edge30 : Recorded c (event c.base 30) t30 t31 := h30.recorded rfl
  let m31 := prepared c.base 31 t31
  have lhs31 := (reg14 m31 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have r15at31 : t31.regs.get? .x15 = some (word c.q.used) := by
    simp (disch := decide) only [t31,t30,t29,t28,advance_other,proceeded,redirected,store_other]
    exact r15at27
  have ex31 := ShellSize.RISCV64.execute_add m31 (.Regidx 14) (.Regidx 15) (.Regidx 15) _ _ _ lhs31 (reg15 _ _ ((prepare_read (by decide)).trans r15at31)) (put15 m31 _)
  let t32 := advanceRegister c.base 31 t31 .x15 (c.dst)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x15 (c.dst) rfl (by decide) rfl ex31
  have edge31 : Recorded c (event c.base 31) t31 t32 := h31.recorded rfl
  let m32 := prepared c.base 32 t32
  have ex32 := Observed.RISCV64.execute_addi m32 _ (.Regidx 0) (.Regidx 13) 28 0 rfl (put13 m32 _)
  let t33 := advanceRegister c.base 32 t32 .x13 (word 28)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x13 (word 28) rfl (by decide) rfl ex32
  have edge32 : Recorded c (event c.base 32) t32 t33 := h32.recorded rfl
  let m33 := prepared c.base 33 t33
  have ex33 := Observed.RISCV64.execute_addi m33 _ (.Regidx 0) (.Regidx 12) 0 0 rfl (put12 m33 _)
  let t34 := advanceRegister c.base 33 t33 .x12 (word 0)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x12 (word 0) rfl (by decide) rfl ex33
  have edge33 : Recorded c (event c.base 33) t33 t34 := h33.recorded rfl
  have r11at34 : t34.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t34,t33,t32,t31,t30,t29,t28,t27,t26,t25,t24,t23,t22,t21,t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.actionPtr
  have r13at34 : t34.regs.get? .x13 = some (word 28) := by
    simp (disch := decide) only [t34,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r15at34 : t34.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t34,t33,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t34,?_,l34,me4,altered e f,r11at34,advance_known _ _ _ _ _ (by decide),r13at34,r15at34⟩
  exact edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (edge20 (edge21 (edge22 (edge23 (edge24 (edge25 (edge26 (edge27 (edge28 (edge29 (edge30 (edge31 (edge32 (edge33 (.done _))))))))))))))))))))))))))))))))))

end Libp2p.OnConnected.RISCV64
