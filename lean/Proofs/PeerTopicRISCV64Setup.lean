import Proofs.PeerTopicRISCV64Finish
noncomputable section
namespace Libp2p.PeerTopic.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem setup (e : Boundary c p s) (hf : fits c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.topic+16,8)), event c.base 1, event c.base 2, event c.base 3 (some (c.actions+8,8)), event c.base 4 (some (c.actions+16,8)), event c.base 5, event c.base 6 (some (c.actions,8)), event c.base 7, event c.base 8, event c.base 9, event c.base 10 (some (c.input,8)), event c.base 11 (some (c.input+8,8)), event c.base 12, event c.base 13 (some (c.actions+16,8)), event c.base 14 (some (c.dst,8)), event c.base 15, event c.base 16 (some (c.dst+8,8)), event c.base 17 (some (c.dst+16,8)), event c.base 18 (some (c.dst+24,8)), event c.base 19, event c.base 20 (some (tail c.actions c.q,8)), event c.base 21 (some (c.dst+32,8)), event c.base 22, event c.base 23, event c.base 24] u ∧
      Inv c p s u 0 ∧ u.mem = (header (storeWord p) c.actions c.q s).mem := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨sz,off,cnt,len,hd,flag⟩ := e.inputs
  have test : ¬(word (room c.q)).toNat < (word (size c.q)).toNat :=
    (enough e.valid).mpr hf
  let t1 := advanceRegister c.base 0 t0 .x13 (word c.q.n)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.topic) (a:=c.topic+16) (word:=word c.q.n) e
    (.Regidx 11) (.Regidx 13) 16 .x13 id rfl (.inl ⟨rfl,Or.inl rfl⟩) (aligned_offset _ 16 e.topicAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans e.topicPtr)) len put13 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.topic+16,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x11).map (fun x => (x + (16#64),8))) = _
    rw [e.topicPtr]; rfl
  let m1 := prepared c.base 1 t1
  have r13at1 : t1.regs.get? .x13 = some (word c.q.n) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex1 := Observed.RISCV64.execute_addi m1 _ (.Regidx 13) (.Regidx 14) (47) _ (reg13 m1 _ ((prepare_read (by decide)).trans r13at1)) (put14 m1 _)
  let t2 := advanceRegister c.base 1 t1 .x14 (word c.q.n + 47)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x14 (word c.q.n + 47) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  let m2 := prepared c.base 2 t2
  have r14at2 : t2.regs.get? .x14 = some (word c.q.n + 47) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex2 := ShellSize.RISCV64.execute_andi m2 _ (.Regidx 14) (.Regidx 14) (-8) _ (reg14 m2 _ ((prepare_read (by decide)).trans r14at2)) (put14 m2 _)
  erw [mask e.valid] at ex2
  let t3 := advanceRegister c.base 2 t2 .x14 (word (size c.q))
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=3) e .x14 (word (size c.q)) rfl (by decide) rfl ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.actions) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.actionPtr
  let t4 := advanceRegister c.base 3 t3 .x15 (word c.q.offset)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.actions) (a:=c.actions+8) (word:=word c.q.offset) e
    (.Regidx 10) (.Regidx 15) 8 .x15 id rfl (.inl ⟨rfl,Or.inr (Or.inr (Or.inl rfl))⟩) (aligned_offset _ 8 e.actionAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at3)) off put15 rfl (by decide) rfl
  have edge3 : Recorded c (event c.base 3 (some (c.actions+8,8))) t3 t4 := by
    apply h3.recorded
    change event c.base 3 ((t3.regs.get? .x10).map (fun x => (x + (8#64),8))) = _
    rw [r10at3]; rfl
  have r10at4 : t4.regs.get? .x10 = some (c.actions) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected,store_other]
    exact r10at3
  let t5 := advanceRegister c.base 4 t4 .x16 (word c.q.count)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.actions) (a:=c.actions+16) (word:=word c.q.count) e
    (.Regidx 10) (.Regidx 16) 16 .x16 id rfl (.inl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩) (aligned_offset _ 16 e.actionAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at4)) cnt put16 rfl (by decide) rfl
  have edge4 : Recorded c (event c.base 4 (some (c.actions+16,8))) t4 t5 := by
    apply h4.recorded
    change event c.base 4 ((t4.regs.get? .x10).map (fun x => (x + (16#64),8))) = _
    rw [r10at4]; rfl
  let m5 := prepared c.base 5 t5
  have r15at5 : t5.regs.get? .x15 = some (word c.q.offset) := by
    simp (disch := decide) only [t5,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r16at5 : t5.regs.get? .x16 = some (word c.q.count) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex5 := Observed.RISCV64.execute_add m5 _ (.Regidx 16) (.Regidx 15) (.Regidx 15) _ _ (reg15 m5 _ ((prepare_read (by decide)).trans r15at5)) (reg16 m5 _ ((prepare_read (by decide)).trans r16at5)) (put15 m5 _)
  let t6 := advanceRegister c.base 5 t5 .x15 (word c.q.offset + word c.q.count)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x15 (word c.q.offset + word c.q.count) rfl (by decide) rfl ex5
  have edge5 : Recorded c (event c.base 5) t5 t6 := h5.recorded rfl
  have r10at6 : t6.regs.get? .x10 = some (c.actions) := by
    simp (disch := decide) only [t6,t5,advance_other,proceeded,redirected,store_other]
    exact r10at4
  let t7 := advanceRegister c.base 6 t6 .x17 (word c.q.extent)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.actions) (a:=c.actions) (word:=word c.q.extent) e
    (.Regidx 10) (.Regidx 17) 0 .x17 id rfl (.inl ⟨rfl,Or.inr (Or.inl rfl)⟩) e.actionAligned (BitVec.add_zero _)
    (reg10 _ _ ((prepare_read (by decide)).trans r10at6)) sz put17 rfl (by decide) rfl
  have edge6 : Recorded c (event c.base 6 (some (c.actions,8))) t6 t7 := by
    apply h6.recorded
    change event c.base 6 ((t6.regs.get? .x10).map (fun x => (x + (0#64),8))) = _
    rw [r10at6];simp only [Option.map_some,BitVec.add_zero]
  let m7 := prepared c.base 7 t7
  have r17at7 : t7.regs.get? .x17 = some (word c.q.extent) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r15at7 : t7.regs.get? .x15 = some (word c.q.offset + word c.q.count) := by
    simp (disch := decide) only [t7,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex7 := Observed.RISCV64.execute_sub m7 _ (.Regidx 15) (.Regidx 17) (.Regidx 17) _ _ (reg17 m7 _ ((prepare_read (by decide)).trans r17at7)) (reg15 m7 _ ((prepare_read (by decide)).trans r15at7)) (put17 m7 _)
  erw [roomEq e.valid] at ex7
  let t8 := advanceRegister c.base 7 t7 .x17 (word (room c.q))
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x17 (word (room c.q)) rfl (by decide) rfl ex7
  have edge7 : Recorded c (event c.base 7) t7 t8 := h7.recorded rfl
  have r17at8 : t8.regs.get? .x17 = some (word (room c.q)) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r14at8 : t8.regs.get? .x14 = some (word (size c.q)) := by
    simp (disch := decide) only [t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex8 := branch8 e l8 r17at8 r14at8
  dsimp only at ex8
  erw [if_neg test] at ex8
  let t9 := proceed c.base 8 t8
  obtain ⟨h8,l9⟩ := l8.fall (j:=9) e rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  let m9 := prepared c.base 9 t9
  have r10at9 : t9.regs.get? .x10 = some (c.actions) := by
    simp (disch := decide) only [t9,t8,t7,advance_other,proceeded,redirected,store_other]
    exact r10at6
  have r15at9 : t9.regs.get? .x15 = some (word c.q.offset + word c.q.count) := by
    simp (disch := decide) only [t9,t8,advance_other,proceeded,redirected,store_other]
    exact r15at7
  have ex9 := Observed.RISCV64.execute_add m9 _ (.Regidx 15) (.Regidx 10) (.Regidx 15) _ _ (reg10 m9 _ ((prepare_read (by decide)).trans r10at9)) (reg15 m9 _ ((prepare_read (by decide)).trans r15at9)) (put15 m9 _)
  erw [destination] at ex9
  let t10 := advanceRegister c.base 9 t9 .x15 (c.dst)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x15 (c.dst) rfl (by decide) rfl ex9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have r12at10 : t10.regs.get? .x12 = some (c.input) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.inputPtr
  let t11 := advanceRegister c.base 10 t10 .x17 (c.q.handle)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.input) (a:=c.input) (word:=c.q.handle) e
    (.Regidx 12) (.Regidx 17) 0 .x17 id rfl (.inl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) e.inputAligned (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans r12at10)) hd put17 rfl (by decide) rfl
  have edge10 : Recorded c (event c.base 10 (some (c.input,8))) t10 t11 := by
    apply h10.recorded
    change event c.base 10 ((t10.regs.get? .x12).map (fun x => (x + (0#64),8))) = _
    rw [r12at10];simp only [Option.map_some,BitVec.add_zero]
  have r12at11 : t11.regs.get? .x12 = some (c.input) := by
    simp (disch := decide) only [t11,advance_other,proceeded,redirected,store_other]
    exact r12at10
  let t12 := advanceRegister c.base 11 t11 .x5 (c.q.subscribed)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.input) (a:=c.input+8) (word:=c.q.subscribed) e
    (.Regidx 12) (.Regidx 5) 8 .x5 id rfl (.inl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩) (aligned_offset _ 8 e.inputAligned (by decide)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans r12at11)) flag put5 rfl (by decide) rfl
  have edge11 : Recorded c (event c.base 11 (some (c.input+8,8))) t11 t12 := by
    apply h11.recorded
    change event c.base 11 ((t11.regs.get? .x12).map (fun x => (x + (8#64),8))) = _
    rw [r12at11]; rfl
  let m12 := prepared c.base 12 t12
  have r16at12 : t12.regs.get? .x16 = some (word c.q.count) := by
    simp (disch := decide) only [t12,t11,t10,t9,t8,t7,t6,advance_other,proceeded,redirected,store_other]
    exact r16at5
  have r14at12 : t12.regs.get? .x14 = some (word (size c.q)) := by
    simp (disch := decide) only [t12,t11,t10,t9,advance_other,proceeded,redirected,store_other]
    exact r14at8
  have ex12 := Observed.RISCV64.execute_add m12 _ (.Regidx 14) (.Regidx 16) (.Regidx 16) _ _ (reg16 m12 _ ((prepare_read (by decide)).trans r16at12)) (reg14 m12 _ ((prepare_read (by decide)).trans r14at12)) (put16 m12 _)
  erw [counted] at ex12
  let t13 := advanceRegister c.base 12 t12 .x16 (word (c.q.count+size c.q))
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x16 (word (c.q.count+size c.q)) rfl (by decide) rfl ex12
  have edge12 : Recorded c (event c.base 12) t12 t13 := h12.recorded rfl
  have r10at13 : t13.regs.get? .x10 = some (c.actions) := by
    simp (disch := decide) only [t13,t12,t11,t10,advance_other,proceeded,redirected,store_other]
    exact r10at9
  have r16at13 : t13.regs.get? .x16 = some (word (c.q.count+size c.q)) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ok13 : c.writable (c.actions+16) := ⟨hf,Or.inl rfl⟩
  let t14 := storeAdvanced p c.base 13 t13 (c.actions+16) (word (c.q.count+size c.q))
  obtain ⟨h13,l14⟩ := l13.store (j:=14) (ptr:=c.actions) (a:=c.actions+16) (word:=word (c.q.count+size c.q)) e
    (.Regidx 16) (.Regidx 10) (16) rfl ok13 (aligned_offset _ 16 e.actionAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at13)) (reg16 _ _ ((prepare_read (by decide)).trans r16at13)) rfl
  have frozen13 : SameOn p t13 t14 c.name :=
    patchAway e ok13 (word (c.q.count+size c.q)) _ (fun _ hx => .inr (.inl hx))
  have edge13 : Recorded c (event c.base 13 (some (c.actions+16,8))) t13 t14 := by
    apply h13.recorded
    change event c.base 13 ((t13.regs.get? .x10).map (fun x => (x + (16#64),8))) = _
    rw [r10at13]; rfl
  have r15at14 : t14.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t14,t13,t12,t11,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r14at14 : t14.regs.get? .x14 = some (word (size c.q)) := by
    simp (disch := decide) only [t14,t13,advance_other,proceeded,redirected,store_other]
    exact r14at12
  have ok14 : c.writable (c.dst) := ⟨hf,Or.inr (Or.inl rfl)⟩
  let t15 := storeAdvanced p c.base 14 t14 (c.dst) (word (size c.q))
  obtain ⟨h14,l15⟩ := l14.store (j:=15) (ptr:=c.dst) (a:=c.dst) (word:=word (size c.q)) e
    (.Regidx 14) (.Regidx 15) (0) rfl ok14 (destAligned e) (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans r15at14)) (reg14 _ _ ((prepare_read (by decide)).trans r14at14)) rfl
  have frozen14 : SameOn p t14 t15 c.name :=
    patchAway e ok14 (word (size c.q)) _ (fun _ hx => .inr (.inl hx))
  have edge14 : Recorded c (event c.base 14 (some (c.dst,8))) t14 t15 := by
    apply h14.recorded
    change event c.base 14 ((t14.regs.get? .x15).map (fun x => (x + (0#64),8))) = _
    rw [r15at14];simp only [Option.map_some,BitVec.add_zero]
  let m15 := prepared c.base 15 t15
  have ex15 := Observed.RISCV64.execute_addi m15 _ (.Regidx 0) (.Regidx 16) (19) 0 rfl (put16 m15 _)
  let t16 := advanceRegister c.base 15 t15 .x16 (19#64)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x16 (19#64) rfl (by decide) rfl ex15
  have edge15 : Recorded c (event c.base 15) t15 t16 := h15.recorded rfl
  have r15at16 : t16.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t16,t15,advance_other,proceeded,redirected,store_other]
    exact r15at14
  have r16at16 : t16.regs.get? .x16 = some (19#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ok16 : c.writable (c.dst+8) := ⟨hf,Or.inr (Or.inr (Or.inl rfl))⟩
  let t17 := storeAdvanced p c.base 16 t16 (c.dst+8) (19#64)
  obtain ⟨h16,l17⟩ := l16.store (j:=17) (ptr:=c.dst) (a:=c.dst+8) (word:=19#64) e
    (.Regidx 16) (.Regidx 15) (8) rfl ok16 (aligned_offset _ 8 (destAligned e) (by decide)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans r15at16)) (reg16 _ _ ((prepare_read (by decide)).trans r16at16)) rfl
  have frozen16 : SameOn p t16 t17 c.name :=
    patchAway e ok16 (19#64) _ (fun _ hx => .inr (.inl hx))
  have edge16 : Recorded c (event c.base 16 (some (c.dst+8,8))) t16 t17 := by
    apply h16.recorded
    change event c.base 16 ((t16.regs.get? .x15).map (fun x => (x + (8#64),8))) = _
    rw [r15at16]; rfl
  have r15at17 : t17.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t17,advance_other,proceeded,redirected,store_other]
    exact r15at16
  have r17at17 : t17.regs.get? .x17 = some (c.q.handle) := by
    simp (disch := decide) only [t17,t16,t15,t14,t13,t12,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ok17 : c.writable (c.dst+16) := ⟨hf,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let t18 := storeAdvanced p c.base 17 t17 (c.dst+16) (c.q.handle)
  obtain ⟨h17,l18⟩ := l17.store (j:=18) (ptr:=c.dst) (a:=c.dst+16) (word:=c.q.handle) e
    (.Regidx 17) (.Regidx 15) (16) rfl ok17 (aligned_offset _ 16 (destAligned e) (by decide)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans r15at17)) (reg17 _ _ ((prepare_read (by decide)).trans r17at17)) rfl
  have frozen17 : SameOn p t17 t18 c.name :=
    patchAway e ok17 (c.q.handle) _ (fun _ hx => .inr (.inl hx))
  have edge17 : Recorded c (event c.base 17 (some (c.dst+16,8))) t17 t18 := by
    apply h17.recorded
    change event c.base 17 ((t17.regs.get? .x15).map (fun x => (x + (16#64),8))) = _
    rw [r15at17]; rfl
  have r15at18 : t18.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t18,advance_other,proceeded,redirected,store_other]
    exact r15at17
  have r5at18 : t18.regs.get? .x5 = some (c.q.subscribed) := by
    simp (disch := decide) only [t18,t17,t16,t15,t14,t13,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ok18 : c.writable (c.dst+24) := ⟨hf,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  let t19 := storeAdvanced p c.base 18 t18 (c.dst+24) (c.q.subscribed)
  obtain ⟨h18,l19⟩ := l18.store (j:=19) (ptr:=c.dst) (a:=c.dst+24) (word:=c.q.subscribed) e
    (.Regidx 5) (.Regidx 15) (24) rfl ok18 (aligned_offset _ 24 (destAligned e) (by decide)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans r15at18)) (reg5 _ _ ((prepare_read (by decide)).trans r5at18)) rfl
  have frozen18 : SameOn p t18 t19 c.name :=
    patchAway e ok18 (c.q.subscribed) _ (fun _ hx => .inr (.inl hx))
  have edge18 : Recorded c (event c.base 18 (some (c.dst+24,8))) t18 t19 := by
    apply h18.recorded
    change event c.base 18 ((t18.regs.get? .x15).map (fun x => (x + (24#64),8))) = _
    rw [r15at18]; rfl
  let m19 := prepared c.base 19 t19
  have r15at19 : t19.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t19,advance_other,proceeded,redirected,store_other]
    exact r15at18
  have r14at19 : t19.regs.get? .x14 = some (word (size c.q)) := by
    simp (disch := decide) only [t19,t18,t17,t16,t15,advance_other,proceeded,redirected,store_other]
    exact r14at14
  have ex19 := Observed.RISCV64.execute_add m19 _ (.Regidx 14) (.Regidx 15) (.Regidx 16) _ _ (reg15 m19 _ ((prepare_read (by decide)).trans r15at19)) (reg14 m19 _ ((prepare_read (by decide)).trans r14at19)) (put16 m19 _)
  let t20 := advanceRegister c.base 19 t19 .x16 (c.dst + word (size c.q))
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x16 (c.dst + word (size c.q)) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t19 t20 := h19.recorded rfl
  have r16at20 : t20.regs.get? .x16 = some (c.dst + word (size c.q)) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have last : c.dst + word (size c.q) + (-8#64) = tail c.actions c.q := by
    rw [BitVec.add_assoc,tail,BitVec.sub_eq_add_neg];rfl
  have al : (tail c.actions c.q).toNat % 8 = 0 := by
    rw [← last]
    exact aligned_offset _ (2^64-8) (aligned_offset _ (size c.q) (destAligned e) (outcome c.q).2.2.2.2) (by decide)
  have ok20 : c.writable (tail c.actions c.q) := ⟨hf,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  let t21 := storeAdvanced p c.base 20 t20 (tail c.actions c.q) (0#64)
  obtain ⟨h20,l21⟩ := l20.store (j:=21) (ptr:=c.dst + word (size c.q)) (a:=tail c.actions c.q) (word:=0#64) e
    (.Regidx 0) (.Regidx 16) (-8) rfl ok20 al last
    (reg16 _ _ ((prepare_read (by decide)).trans r16at20)) rfl rfl
  have frozen20 : SameOn p t20 t21 c.name :=
    patchAway e ok20 (0#64) _ (fun _ hx => .inr (.inl hx))
  have edge20 : Recorded c (event c.base 20 (some (tail c.actions c.q,8))) t20 t21 := by
    apply h20.recorded
    change event c.base 20 ((t20.regs.get? .x16).map (fun x => (x + (-8#64),8))) = _
    rw [r16at20];simp only [Option.map_some,last]
  have r15at21 : t21.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t21,t20,advance_other,proceeded,redirected,store_other]
    exact r15at19
  have r13at21 : t21.regs.get? .x13 = some (word c.q.n) := by
    simp (disch := decide) only [t21,t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact r13at1
  have ok21 : c.writable (c.dst+32) := ⟨hf,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))⟩
  let t22 := storeAdvanced p c.base 21 t21 (c.dst+32) (word c.q.n)
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (ptr:=c.dst) (a:=c.dst+32) (word:=word c.q.n) e
    (.Regidx 13) (.Regidx 15) (32) rfl ok21 (aligned_offset _ 32 (destAligned e) (by decide)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans r15at21)) (reg13 _ _ ((prepare_read (by decide)).trans r13at21)) rfl
  have frozen21 : SameOn p t21 t22 c.name :=
    patchAway e ok21 (word c.q.n) _ (fun _ hx => .inr (.inl hx))
  have edge21 : Recorded c (event c.base 21 (some (c.dst+32,8))) t21 t22 := by
    apply h21.recorded
    change event c.base 21 ((t21.regs.get? .x15).map (fun x => (x + (32#64),8))) = _
    rw [r15at21]; rfl
  let m22 := prepared c.base 22 t22
  have r11at22 : t22.regs.get? .x11 = some (c.topic) := by
    simp (disch := decide) only [t22,t21,t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.topicPtr
  have ex22 := Observed.RISCV64.execute_addi m22 _ (.Regidx 11) (.Regidx 11) (32) _ (reg11 m22 _ ((prepare_read (by decide)).trans r11at22)) (put11 m22 _)
  let t23 := advanceRegister c.base 22 t22 .x11 (c.topic+32)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x11 (c.topic+32) rfl (by decide) rfl ex22
  have edge22 : Recorded c (event c.base 22) t22 t23 := h22.recorded rfl
  let m23 := prepared c.base 23 t23
  have r15at23 : t23.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t23,t22,advance_other,proceeded,redirected,store_other]
    exact r15at21
  have ex23 := Observed.RISCV64.execute_addi m23 _ (.Regidx 15) (.Regidx 15) (40) _ (reg15 m23 _ ((prepare_read (by decide)).trans r15at23)) (put15 m23 _)
  let t24 := advanceRegister c.base 23 t23 .x15 (c.dst+40)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x15 (c.dst+40) rfl (by decide) rfl ex23
  have edge23 : Recorded c (event c.base 23) t23 t24 := h23.recorded rfl
  let m24 := prepared c.base 24 t24
  have ex24 := Observed.RISCV64.execute_addi m24 _ (.Regidx 0) (.Regidx 12) (0) 0 rfl (put12 m24 _)
  let t25 := advanceRegister c.base 24 t24 .x12 (word 0)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x12 (word 0) rfl (by decide) rfl ex24
  have edge24 : Recorded c (event c.base 24) t24 t25 := h24.recorded rfl
  have r11at25 : t25.regs.get? .x11 = some (c.topic+32) := by
    simp (disch := decide) only [t25,t24,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r12at25 : t25.regs.get? .x12 = some (word 0) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r13at25 : t25.regs.get? .x13 = some (word c.q.n) := by
    simp (disch := decide) only [t25,t24,t23,t22,advance_other,proceeded,redirected,store_other]
    exact r13at21
  have r15at25 : t25.regs.get? .x15 = some (c.dst+40) := by
    simp (disch := decide) only [t25,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t25,?_,⟨l25,r11at25,r12at25,r13at25,r15at25,?_⟩,rfl⟩
  · exact edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (edge20 (edge21 (edge22 (edge23 (edge24 (.done _)))))))))))))))))))))))))
  · intro x hx
    exact (frozen21 x hx).trans ((frozen20 x hx).trans ((frozen18 x hx).trans ((frozen17 x hx).trans ((frozen16 x hx).trans ((frozen14 x hx).trans (frozen13 x hx))))))

end Libp2p.PeerTopic.RISCV64
