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

theorem shortBuffer (e : Boundary c p s) (hi : inTable c.q) (hd : dialing c.q) (ht : tcp c.q) (hf : ¬fits c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.input+16,8)), event c.base 1, event c.base 2, event c.base 3 (some (c.state+1304,8)), event c.base 4, event c.base 5, event c.base 6, event c.base 7 (some (c.state+1296,8)), event c.base 8, event c.base 9, event c.base 10 (some (c.slot,8)), event c.base 11, event c.base 12, event c.base 13, event c.base 14, event c.base 15, event c.base 16 (some (c.slot+8,8)), event c.base 17, event c.base 18, event c.base 19 (some (c.slot+152,8)), event c.base 20, event c.base 21] u ∧
      Live c p s u 41 ∧ u.mem = s.mem := by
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
  erw [if_pos (cap.mpr hf)] at ex21
  let t22 := redirect c.base 21 41 t21
  obtain ⟨h21,l22⟩ := l21.taken (j:=41) e ex21
  have edge21 : Recorded c (event c.base 21) t21 t22 := h21.recorded rfl
  refine ⟨t22,?_,l22,rfl⟩
  exact edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (edge20 (edge21 (.done _))))))))))))))))))))))

end Libp2p.OnConnected.RISCV64
