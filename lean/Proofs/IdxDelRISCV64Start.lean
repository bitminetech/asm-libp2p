import Proofs.IdxDelRISCV64Frame
noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (startTrace c.base c.key) u ∧
      HashStart c p s u (word c.q.slots) (s.regs.get? .x17) c.q.target ∧ u.mem = s.mem := by
  have initial : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨data0,data1,data2,_⟩ := e.data
  let t0 := s
  have l0 := initial
  have ok0 : c.readable (c.key) 8 := by simpa [word] using readHeader e (i:=0) (by decide)
  let t1 := advanceRegister c.base 0 t0 .x13 (word c.q.slots)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.key) (a:=c.key) (word:=word c.q.slots) e
    (.Regidx 11) (.Regidx 13) 0 .x13 id rfl ok0 ok0.1 (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans e.queryPointer)) data0 put13 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.key,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x11).map (fun x => (x + (0#64),8))) = _
    rw [e.queryPointer]; simp only [Option.map_some,BitVec.add_zero]
  have r11at1 : t1.regs.get? .x11 = some (c.key) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact e.queryPointer
  have ok1 : c.readable (c.key+8) 8 := by simpa [word] using readHeader e (i:=1) (by decide)
  let t2 := advanceRegister c.base 1 t1 .x14 (word c.q.target.index)
  obtain ⟨h1,l2⟩ := l1.load (j:=2) (ptr:=c.key) (a:=c.key+8) (word:=word c.q.target.index) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok1 ok1.1 rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at1)) data1 put14 rfl (by decide) rfl
  have edge1 : Recorded c (event c.base 1 (some (c.key+8,8))) t1 t2 := by
    apply h1.recorded
    change event c.base 1 ((t1.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [r11at1]; rfl
  have r11at2 : t2.regs.get? .x11 = some (c.key) := by
    simp (disch := decide) only [t2,advance_other,proceeded,redirected,store_other]
    exact r11at1
  have ok2 : c.readable (c.key+16) 8 := by simpa [word] using readHeader e (i:=2) (by decide)
  let t3 := advanceRegister c.base 2 t2 .x15 (word c.q.stride)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.key) (a:=c.key+16) (word:=word c.q.stride) e
    (.Regidx 11) (.Regidx 15) 16 .x15 id rfl ok2 ok2.1 rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at2)) data2 put15 rfl (by decide) rfl
  have edge2 : Recorded c (event c.base 2 (some (c.key+16,8))) t2 t3 := by
    apply h2.recorded
    change event c.base 2 ((t2.regs.get? .x11).map (fun x => (x + (16#64),8))) = _
    rw [r11at2]; rfl
  let m3 := prepared c.base 3 t3
  have r13at3 : t3.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex3 := Observed.RISCV64.execute_addi m3 _ (.Regidx 13) (.Regidx 16) (0) _ (reg13 m3 _ ((prepare_read (by decide)).trans r13at3)) (put16 m3 _)
  erw [show sign_extend (m:=64) (0 : BitVec 12) = 0#64 by rfl,BitVec.add_zero] at ex3
  let t4 := advanceRegister c.base 3 t3 .x16 (word c.q.slots)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x16 (word c.q.slots) rfl (by decide) rfl ex3
  have edge3 : Recorded c (event c.base 3) t3 t4 := h3.recorded rfl
  let m4 := prepared c.base 4 t4
  have r14at4 : t4.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t4,t3,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex4 := Observed.RISCV64.execute_addi m4 _ (.Regidx 14) (.Regidx 5) (0) _ (reg14 m4 _ ((prepare_read (by decide)).trans r14at4)) (put5 m4 _)
  erw [show sign_extend (m:=64) (0 : BitVec 12) = 0#64 by rfl,BitVec.add_zero] at ex4
  let t5 := advanceRegister c.base 4 t4 .x5 (word c.q.target.index)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x5 (word c.q.target.index) rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  have r10at5 : t5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.statePointer
  have r12at5 : t5.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.tablePointer
  have r13at5 : t5.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t5,t4,advance_other,proceeded,redirected,store_other]
    exact r13at3
  have r14at5 : t5.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t5,advance_other,proceeded,redirected,store_other]
    exact r14at4
  have r15at5 : t5.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t5,t4,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r16at5 : t5.regs.get? .x16 = some (word c.q.slots) := by
    simp (disch := decide) only [t5,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r17at5 : t5.regs.get? .x17 = s.regs.get? .x17 := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact rfl
  have r5at5 : t5.regs.get? .x5 = some (word c.q.target.index) := by
    exact (advance_known _ _ _ _ _ (by decide))
  exact ⟨t5,edge0 (edge1 (edge2 (edge3 (edge4 (.done _))))),⟨⟨l5,r10at5,r12at5,r13at5,r14at5,r15at5,r16at5,r17at5⟩,r5at5⟩,rfl⟩

end Libp2p.IdxDel.RISCV64
