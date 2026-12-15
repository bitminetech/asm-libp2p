import Proofs.QFinRISCV64Finish
import Proofs.BehaviourPenaltyRISCV64Retire
noncomputable section
namespace Libp2p.QFin.RISCV64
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

theorem found (e : Boundary c p s) (hi : hasKey c.q) (hm : mapped c.q) (hl : live c.q) (hs : same c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.input+16,8)), event c.base 1, event c.base 2, event c.base 3 (some (c.state+1320,8)), event c.base 4, event c.base 5 (some (c.state+1488,8)), event c.base 6, event c.base 7, event c.base 8, event c.base 9 (some (entry c.state c.q,4)), event c.base 10, event c.base 11 (some (c.state+1312,8)), event c.base 12, event c.base 13, event c.base 14, event c.base 15, event c.base 16 (some (c.slot,8)), event c.base 17, event c.base 18, event c.base 19 (some (c.slot+16,8)), event c.base 20, event c.base 23, event c.base 24] u ∧
      Ready c p s u := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨handle,count,table,start,field,fields⟩ := e.inputs
  have mapAligned : (entry c.state c.q).toNat % 4 = 0 := by
    rw [entryEq,word,BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),
      BitVec.toNat_ofNat,Nat.add_mod,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
    have al : c.state.toNat % 4 = 0 := by
      have h := e.stateAligned
      omega
    have fit : (query c.q).mapWord % 4 = 0 :=
      (QStreamBind.map_fits (handle := c.q.id) c.q.layout ((keyBound c.q).mp hi)).2
    rw [al,fit]
  have ix := congrArg (BitVec.setWidth 64) (field hi)
  obtain ⟨header,bound⟩ := fields hi hm
  have aligned : c.slot.toNat % 8 = 0 := by
    unfold Call.slot
    rw [recordEq]
    apply aligned_offset _ _ e.stateAligned
    have al := c.q.layout.streams.aligned
    change (c.q.geom.start + c.q.index.toNat * 368) % 8 = 0
    omega
  let t1 := advanceRegister c.base 0 t0 .x12 (c.q.id)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.input) (a:=c.input+16) (word:=c.q.id) e
    (.Regidx 12) (.Regidx 12) 16 .x12 id rfl (.inl ⟨rfl,.inl rfl⟩) (aligned_offset _ 16 e.inputAligned (by decide)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans e.inputPtr)) handle put12 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.input+16,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x12).map (fun x => (x + 16#64,8))) = _
    rw [e.inputPtr]; rfl
  let m1 := prepared c.base 1 t1
  have lhs1 := (reg12 m1 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex1 := Slot.RISCV64.execute_slli m1 _ (.Regidx 12) (.Regidx 13) _ lhs1 (put13 m1 _)
  let t2 := advanceRegister c.base 1 t1 .x13 (c.q.id <<< 32)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x13 (c.q.id <<< 32) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  let m2 := prepared c.base 2 t2
  have lhs2 := (reg13 m2 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex2 := Slot.RISCV64.execute_srli m2 _ (.Regidx 13) (.Regidx 13) _ lhs2 (put13 m2 _)
  simp only [Slot.RISCV64.high_shift_low] at ex2
  let t3 := advanceRegister c.base 2 t2 .x13 (key c.q)
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=3) e .x13 (key c.q) rfl (by decide) rfl ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected]
    exact e.statePtr
  let t4 := advanceRegister c.base 3 t3 .x14 (word c.q.geom.count)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.state) (a:=c.state+1320) (word:=word c.q.geom.count) e
    (.Regidx 10) (.Regidx 14) 1320 .x14 id rfl (.inl ⟨rfl,.inr (.inl rfl)⟩) (aligned_offset _ 1320 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at3)) count put14 rfl (by decide) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.state+1320,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x10).map (fun x => (x + 1320#64,8))) = _
    rw [r10at3]; rfl
  have r13at4 : t4.regs.get? .x13 = some (key c.q) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex4 := branch4 e l4 r13at4 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex4
  erw [if_pos hi] at ex4
  let t5 := proceed c.base 4 t4
  obtain ⟨h4,l5⟩ := l4.fall (j:=5) e rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  have r10at5 : t5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t5,t4,advance_other,proceeded,redirected]
    exact r10at3
  let t6 := advanceRegister c.base 5 t5 .x15 (word c.q.map)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.state) (a:=c.state+1488) (word:=word c.q.map) e
    (.Regidx 10) (.Regidx 15) 1488 .x15 id rfl (.inl ⟨rfl,.inr (.inr (.inl rfl))⟩) (aligned_offset _ 1488 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at5)) table put15 rfl (by decide) rfl
  have edge5 : Recorded c (event c.base 5 (some (c.state+1488,8))) t5 t6 := by
    apply h5.recorded
    change event c.base 5 ((t5.regs.get? .x10).map (fun x => (x + 1488#64,8))) = _
    rw [r10at5]; rfl
  let m6 := prepared c.base 6 t6
  have r10at6 : t6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t6,advance_other,proceeded,redirected]
    exact r10at5
  have lhs6 := (reg10 m6 _ ((prepare_read (by decide)).trans r10at6))
  have ex6 := ShellSize.RISCV64.execute_add m6 (.Regidx 10) (.Regidx 15) (.Regidx 15) _ _ _ lhs6 (reg15 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put15 m6 _)
  let t7 := advanceRegister c.base 6 t6 .x15 (c.state + word c.q.map)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x15 (c.state + word c.q.map) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  let m7 := prepared c.base 7 t7
  have r13at7 : t7.regs.get? .x13 = some (key c.q) := by
    simp (disch := decide) only [t7,t6,t5,advance_other,proceeded,redirected]
    exact r13at4
  have lhs7 := (reg13 m7 _ ((prepare_read (by decide)).trans r13at7))
  have ex7 := KeepOutbound.RISCV64.execute_slli2 m7 _ _ (.Regidx 13) (.Regidx 13) lhs7 (put13 m7 _)
  let t8 := advanceRegister c.base 7 t7 .x13 (key c.q <<< 2)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x13 (key c.q <<< 2) rfl (by decide) rfl ex7
  have edge7 : Recorded c (event c.base 7) t7 t8 := h7.recorded rfl
  let m8 := prepared c.base 8 t8
  have r15at8 : t8.regs.get? .x15 = some (c.state + word c.q.map) := by
    simp (disch := decide) only [t8,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs8 := (reg15 m8 _ ((prepare_read (by decide)).trans r15at8))
  have ex8 := ShellSize.RISCV64.execute_add m8 (.Regidx 15) (.Regidx 13) (.Regidx 15) _ _ _ lhs8 (reg13 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put15 m8 _)
  let t9 := advanceRegister c.base 8 t8 .x15 (entry c.state c.q)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x15 (entry c.state c.q) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  let t10 := advanceRegister c.base 9 t9 .x13 (idx c.q)
  obtain ⟨h9,l10⟩ := l9.load32 (j:=10) (ptr:=entry c.state c.q) (a:=entry c.state c.q) (word:=idx c.q) e
    (.Regidx 15) (.Regidx 13) 0 .x13 id rfl (.inr (.inl ⟨rfl,hi,rfl⟩)) mapAligned (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) ix put13 rfl (by decide) rfl
  have edge9 : Recorded c (event c.base 9 (some (entry c.state c.q,4))) t9 t10 := by
    apply h9.recorded
    change event c.base 9 ((t9.regs.get? .x15).map (fun x => (x + 0#64,4))) = _
    rw [(advance_known _ _ _ _ _ (by decide))]; simp
  have r14at10 : t10.regs.get? .x14 = some (word c.q.geom.count) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex10 := branch10 e l10 (advance_known _ _ _ _ _ (by decide)) r14at10
  dsimp only at ex10
  erw [if_pos hm] at ex10
  let t11 := proceed c.base 10 t10
  obtain ⟨h10,l11⟩ := l10.fall (j:=11) e rfl ex10
  have edge10 : Recorded c (event c.base 10) t10 t11 := h10.recorded rfl
  have r10at11 : t11.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t11,t10,t9,t8,t7,advance_other,proceeded,redirected]
    exact r10at6
  let t12 := advanceRegister c.base 11 t11 .x14 (word c.q.geom.start)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.state) (a:=c.state+1312) (word:=word c.q.geom.start) e
    (.Regidx 10) (.Regidx 14) 1312 .x14 id rfl (.inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩) (aligned_offset _ 1312 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at11)) start put14 rfl (by decide) rfl
  have edge11 : Recorded c (event c.base 11 (some (c.state+1312,8))) t11 t12 := by
    apply h11.recorded
    change event c.base 11 ((t11.regs.get? .x10).map (fun x => (x + 1312#64,8))) = _
    rw [r10at11]; rfl
  let m12 := prepared c.base 12 t12
  have ex12 := Observed.RISCV64.execute_addi m12 _ (.Regidx 0) (.Regidx 15) 368 0 rfl (put15 m12 _)
  let t13 := advanceRegister c.base 12 t12 .x15 (368#64)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x15 (368#64) rfl (by decide) rfl ex12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  let m13 := prepared c.base 13 t13
  have r13at13 : t13.regs.get? .x13 = some (idx c.q) := by
    simp (disch := decide) only [t13,t12,t11,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs13 := (reg13 m13 _ ((prepare_read (by decide)).trans r13at13))
  have ex13 := ShellSize.RISCV64.execute_multiply m13 (.Regidx 13) (.Regidx 15) (.Regidx 15) _ _ _ lhs13 (reg15 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put15 m13 _)
  let t14 := advanceRegister c.base 13 t13 .x15 (idx c.q * 368#64)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x15 (idx c.q * 368#64) rfl (by decide) rfl ex13
  have edge13 : Recorded c (event c.base 13) t13 t14 := h13.recorded rfl
  let m14 := prepared c.base 14 t14
  have lhs14 := (reg15 m14 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have r14at14 : t14.regs.get? .x14 = some (word c.q.geom.start) := by
    simp (disch := decide) only [t14,t13,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex14 := ShellSize.RISCV64.execute_add m14 (.Regidx 15) (.Regidx 14) (.Regidx 15) _ _ _ lhs14 (reg14 _ _ ((prepare_read (by decide)).trans r14at14)) (put15 m14 _)
  let t15 := advanceRegister c.base 14 t14 .x15 (idx c.q * 368#64 + word c.q.geom.start)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x15 (idx c.q * 368#64 + word c.q.geom.start) rfl (by decide) rfl ex14
  have edge14 : Recorded c (event c.base 14) t14 t15 := h14.recorded rfl
  let m15 := prepared c.base 15 t15
  have r10at15 : t15.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t15,t14,t13,t12,advance_other,proceeded,redirected]
    exact r10at11
  have lhs15 := (reg10 m15 _ ((prepare_read (by decide)).trans r10at15))
  have ex15 := ShellSize.RISCV64.execute_add m15 (.Regidx 10) (.Regidx 15) (.Regidx 10) _ _ _ lhs15 (reg15 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) (put10 m15 _)
  let t16 := advanceRegister c.base 15 t15 .x10 (c.slot)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x10 (c.slot) rfl (by decide) rfl ex15
  have edge15 : Recorded c (event c.base 15) t15 t16 := h15.recorded rfl
  let t17 := advanceRegister c.base 16 t16 .x14 (c.q.header)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.slot) (a:=c.slot) (word:=c.q.header) e
    (.Regidx 10) (.Regidx 14) 0 .x14 id rfl (.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨hi,hm,.inl rfl⟩)))⟩) aligned (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))) header put14 rfl (by decide) rfl
  have edge16 : Recorded c (event c.base 16 (some (c.slot,8))) t16 t17 := by
    apply h16.recorded
    change event c.base 16 ((t16.regs.get? .x10).map (fun x => (x + 0#64,8))) = _
    rw [(advance_known _ _ _ _ _ (by decide))]; simp
  let m17 := prepared c.base 17 t17
  have lhs17 := (reg14 m17 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have ex17 := Slot.RISCV64.execute_srli m17 _ (.Regidx 14) (.Regidx 15) _ lhs17 (put15 m17 _)
  let t18 := advanceRegister c.base 17 t17 .x15 (Slot.high32 c.q.header)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x15 (Slot.high32 c.q.header) rfl (by decide) rfl ex17
  have edge17 : Recorded c (event c.base 17) t17 t18 := h17.recorded rfl
  have ex18 := branch18 e l18 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex18
  erw [if_neg hl] at ex18
  let t19 := proceed c.base 18 t18
  obtain ⟨h18,l19⟩ := l18.fall (j:=19) e rfl ex18
  have edge18 : Recorded c (event c.base 18) t18 t19 := h18.recorded rfl
  have r10at19 : t19.regs.get? .x10 = some (c.slot) := by
    simp (disch := decide) only [t19,t18,t17,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  let t20 := advanceRegister c.base 19 t19 .x15 (c.q.bound)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.slot) (a:=c.slot+16) (word:=c.q.bound) e
    (.Regidx 10) (.Regidx 15) 16 .x15 id rfl (.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨hi,hm,.inr rfl⟩)))⟩) (aligned_offset _ 16 aligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at19)) bound put15 rfl (by decide) rfl
  have edge19 : Recorded c (event c.base 19 (some (c.slot+16,8))) t19 t20 := by
    apply h19.recorded
    change event c.base 19 ((t19.regs.get? .x10).map (fun x => (x + 16#64,8))) = _
    rw [r10at19]; rfl
  have r12at20 : t20.regs.get? .x12 = some (c.q.id) := by
    simp (disch := decide) only [t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex20 := branch20 e l20 (advance_known _ _ _ _ _ (by decide)) r12at20
  dsimp only at ex20
  erw [if_pos hs] at ex20
  let t21 := redirect c.base 20 23 t20
  obtain ⟨h20,l21⟩ := l20.taken (j:=23) e ex20
  have edge20 : Recorded c (event c.base 20) t20 t21 := h20.recorded rfl
  let m23 := prepared c.base 23 t21
  have r14at21 : t21.regs.get? .x14 = some (c.q.header) := by
    simp (disch := decide) only [t21,t20,t19,t18,advance_other,proceeded,redirected]
    exact (advance_known _ _ _ _ _ (by decide))
  have lhs23 := (reg14 m23 _ ((prepare_read (by decide)).trans r14at21))
  have ex23 := Slot.RISCV64.execute_slli m23 _ (.Regidx 14) (.Regidx 14) _ lhs23 (put14 m23 _)
  let t22 := advanceRegister c.base 23 t21 .x14 (c.q.header <<< 32)
  obtain ⟨h23,l22⟩ := l21.writeReg (j:=24) e .x14 (c.q.header <<< 32) rfl (by decide) rfl ex23
  have edge23 : Recorded c (event c.base 23) t21 t22 := h23.recorded rfl
  let m24 := prepared c.base 24 t22
  have lhs24 := (reg14 m24 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide))))
  have r13at22 : t22.regs.get? .x13 = some (idx c.q) := by
    simp (disch := decide) only [t22,t21,t20,t19,t18,t17,t16,t15,t14,advance_other,proceeded,redirected]
    exact r13at13
  have ex24 := Room.RISCV64.execute_or m24 _ (.Regidx 14) (.Regidx 13) (.Regidx 5) _ _ lhs24 (reg13 _ _ ((prepare_read (by decide)).trans r13at22)) (put5 m24 _)
  let t23 := advanceRegister c.base 24 t22 .x5 (token c.q)
  have h24 : Edge c 24 t22 t23 := by
    apply l22.step e ex24
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  have stable := advance_stable l22.stable c.base 24 .x5 (token c.q) rfl
  have pc : t23.regs.get? .PC = some (c.base+100) := by
    change (put _ .PC (sequentialTarget c.base 24)).regs.get? .PC = _
    rw [read_put]
    change some (c.base + 96#64 + 4#64) = _
    rw [BitVec.add_assoc]; rfl
  have edge24 : Recorded c (event c.base 24) t22 t23 := h24.recorded rfl
  have r10at23 : t23.regs.get? .x10 = some (c.slot) := by
    simp (disch := decide) only [t23,t22,t21,t20,advance_other,proceeded,redirected]
    exact r10at19
  have r11at23 : t23.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t23,t22,t21,t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected]
    exact e.actionPtr
  refine ⟨t23,?_,stable,rfl,pc,r10at23,r11at23,advance_known _ _ _ _ _ (by decide)⟩
  exact edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (edge20 (edge23 (edge24 (.done _)))))))))))))))))))))))

end Libp2p.QFin.RISCV64
