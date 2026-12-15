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



theorem short (e : Boundary c p s) (hf : ¬fits c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.topic+16,8)), event c.base 1, event c.base 2, event c.base 3 (some (c.actions+8,8)), event c.base 4 (some (c.actions+16,8)), event c.base 5, event c.base 6 (some (c.actions,8)), event c.base 7, event c.base 8] u ∧
      Live c p s u 34 ∧ u.mem = s.mem := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨sz,off,cnt,len,hd,flag⟩ := e.inputs
  have test : (word (room c.q)).toNat < (word (size c.q)).toNat :=
    Classical.byContradiction (mt (enough e.valid).mp hf)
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
  erw [if_pos test] at ex8
  let t9 := redirect c.base 8 34 t8
  obtain ⟨h8,l9⟩ := l8.taken (j:=34) e ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  exact ⟨t9,edge0 (edge1 (edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (.done _))))))))),l9,rfl⟩

end Libp2p.PeerTopic.RISCV64
