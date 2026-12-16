import Proofs.StreamQueueRISCV64Stack
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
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



def Ready (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 13 ∧ t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x11 = some c.key ∧ t.regs.get? .x12 = some c.src ∧
  t.regs.get? .x13 = some c.q.offset ∧ t.mem = (postAlloc c p s).mem

theorem check (e : Boundary c p s) (h : AfterAlloc c p s t) :
    ∃ u, Segment c.base c.caller t (checkTrace c) u ∧
      (if c.q.offset = 0 then Live c p s u 37 ∧ u.regs.get? .x2 = some c.frame ∧ u.mem = (postAlloc c p s).mem
       else Ready c p s u) := by
  obtain ⟨l8,sp,m⟩ := h
  obtain ⟨v0,v1,v2,_⟩ := spilled e m
  have offset := offsetRead e m
  let m8 := t
  have p8 : m8.regs.get? .x2 = some (c.frame) := sp
  have ok8 : c.readable (c.frame) 8 := .inl ⟨rfl,.inl (.inl rfl)⟩
  let m9 := advanceRegister c.base 8 m8 .x10 (c.state)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.frame) (a:=c.frame) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 0 .x10 id rfl ok8 (e.access _ (.inl ok8)).1 (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans p8)) v0 put10 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.frame,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x2).map (fun x => (x + (0#64),8))) = _
    rw [p8]; simp only [Option.map_some,BitVec.add_zero]
  have p9 : m9.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m9,advance_other,store_other,advance_known,redirected,proceeded,m8,sp]
  have ok9 : c.readable (c.frame+8) 8 := .inl ⟨rfl,.inl (.inr (.inl rfl))⟩
  let m10 := advanceRegister c.base 9 m9 .x11 (c.key)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.frame) (a:=c.frame+8) (word:=c.key) e
    (.Regidx 2) (.Regidx 11) 8 .x11 id rfl ok9 (e.access _ (.inl ok9)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p9)) v1 put11 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+8,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p9]; rfl
  have p10 : m10.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m10,m9,advance_other,store_other,advance_known,redirected,proceeded,m8,sp]
  have ok10 : c.readable (c.frame+16) 8 := .inl ⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩
  let m11 := advanceRegister c.base 10 m10 .x12 (c.src)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.frame) (a:=c.frame+16) (word:=c.src) e
    (.Regidx 2) (.Regidx 12) 16 .x12 id rfl ok10 (e.access _ (.inl ok10)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p10)) v2 put12 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+16,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p10]; rfl
  have p11 : m11.regs.get? .x11 = some (c.key) := by
    simp (disch := decide) only [m11,m10,m9,advance_other,store_other,advance_known,redirected,proceeded,m8,sp]
  have ok11 : c.readable (c.key) 8 := .inl ⟨rfl,.inr (.inl rfl)⟩
  let m12 := advanceRegister c.base 11 m11 .x13 (c.q.offset)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.key) (a:=c.key) (word:=c.q.offset) e
    (.Regidx 11) (.Regidx 13) 0 .x13 id rfl ok11 (e.access _ (.inl ok11)).1 (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans p11)) offset put13 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.key,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x11).map (fun x => (x + (0#64),8))) = _
    rw [p11]; simp only [Option.map_some,BitVec.add_zero]

  have val : m12.regs.get? .x13 = some c.q.offset := advance_known _ _ _ _ _ (by decide)
  have test := branch12 e l12 val
  dsimp only at test
  by_cases emp : c.q.offset = 0
  · rw [if_pos emp] at test
    obtain ⟨h12,l37⟩ := l12.taken (j:=37) e test
    let m37 := redirect c.base 12 37 m12
    have r12 : Recorded c (event c.base 12) m12 m37 := h12.recorded rfl
    simp only [if_pos emp]
    refine ⟨m37,r8 (r9 (r10 (r11 (r12 (.done _))))),l37,?_,m⟩
    simp (disch := decide) only [m37,m12,m11,m10,m9,m8,advance_other,redirected,sp]
  rw [if_neg emp] at test
  obtain ⟨h12,l13⟩ := l12.fall (j:=13) e rfl test
  let m13 := proceed c.base 12 m12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  simp only [if_neg emp]
  refine ⟨m13,r8 (r9 (r10 (r11 (r12 (.done _))))),l13,?_,?_,?_,?_,?_,m⟩
  all_goals simp (disch := decide) only [m13,m12,m11,m10,m9,m8,advance_other,advance_known,proceeded,sp]

theorem failed (e : Boundary c p s) (nz : c.q.count ≠ 0) (zero : c.q.offset = 0)
    (l37 : Live c p s t 37) (sp : t.regs.get? .x2 = some c.frame) (m : t.mem = (postAlloc c p s).mem) :
    ∃ u, Segment c.base c.caller t (failTrace c) u ∧ Resume c p s u := by
  have ex := Observed.RISCV64.execute_addi (prepared c.base 37 t) _ (.Regidx 0) (.Regidx 10) 1 0 rfl (put10 _ _)
  let m38 := advanceRegister c.base 37 t .x10 (1#64)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x10 (1#64) rfl (by decide) rfl ex
  have r37 : Recorded c (event c.base 37) t m38 := h37.recorded rfl
  refine ⟨m38,r37 (.done _),l38.stable,l38.pc,?_,?_,?_,?_,(spilled e m).2.2.2⟩
  · simp (disch := decide) only [m38,advance_other,sp]
  · rw [status,if_neg nz,if_pos zero]; exact advance_known _ _ _ _ _ (by decide)
  · rw [result,if_neg nz,reference,if_neg nz]
    dsimp only
    rw [if_pos zero]; exact m
  · exact ((priorFrame e).change (u:=m38) m).weaken (priorOwned c)

end Libp2p.StreamQueue.RISCV64
