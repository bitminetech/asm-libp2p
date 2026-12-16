import Proofs.StreamQueueRISCV64Check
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



def Inspected (c : Call) (p : Mapping) (s t : Machine) (i : Fin 41) :=
  Live c p s t i ∧ t.regs.get? .x2 = some c.frame ∧ t.regs.get? .x10 = some c.state ∧
  t.regs.get? .x12 = some c.src ∧ t.regs.get? .x13 = some c.q.offset ∧
  t.regs.get? .x14 = some (slot c.state c.q) ∧ t.regs.get? .x15 = some (word c.q.count) ∧
  t.regs.get? .x16 = some (GSAlloc.link c.q.tail) ∧ t.regs.get? .x17 = some (word c.q.pending) ∧
  t.mem = (postAlloc c p s).mem

theorem inspect (e : Boundary c p s) (h : Ready c p s t) :
    ∃ u, Segment c.base c.caller t (inspectTrace c) u ∧
      Inspected c p s u (if c.q.tail = none then 20 else 22) := by
  obtain ⟨l13,sp,base,key,source,off,mem⟩ := h
  let m13 := t
  have f := (priorFrame e).change mem
  have row := (f.wordEq e.rowApart).trans e.data.stream
  have count := (f.wordEq e.countApart).trans e.data.count
  have tail := (f.wordEq e.tailApart).trans e.data.tail
  have total := (f.wordEq e.totalApart).trans e.data.pending
  have p13 : m13.regs.get? .x11 = some (c.key) := key
  have ok13 : c.readable (c.key+16) 8 := .inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  let m14 := advanceRegister c.base 13 m13 .x14 (word c.q.stream)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.key) (a:=c.key+16) (word:=word c.q.stream) e
    (.Regidx 11) (.Regidx 14) 16 .x14 id rfl ok13 (e.access _ (.inl ok13)).1 rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p13)) row put14 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.key+16,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x11).map (fun x => (x + (16#64),8))) = _
    rw [p13]; rfl
  have state : m14.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m14,m13,advance_other,base]
  have field : m14.regs.get? .x14 = some (word c.q.stream) := advance_known _ _ _ _ _ (by decide)
  have add14 := Observed.RISCV64.execute_add (prepared c.base 14 m14) _
    (.Regidx 14) (.Regidx 10) (.Regidx 14) (c.state) (word c.q.stream)
    (reg10 _ _ ((prepare_read (by decide)).trans state))
    (reg14 _ _ ((prepare_read (by decide)).trans field)) (put14 _ _)
  let m15 := advanceRegister c.base 14 m14 .x14 (slot c.state c.q)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x14 (slot c.state c.q) rfl (by decide) rfl add14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have p15 : m15.regs.get? .x11 = some (c.key) := by
    simp (disch := decide) only [m15,m14,m13,advance_other,store_other,advance_known,redirected,proceeded,key]
  have ok15 : c.readable (c.key+8) 8 := .inl ⟨rfl,.inr (.inr (.inl rfl))⟩
  let m16 := advanceRegister c.base 15 m15 .x15 (word c.q.count)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.key) (a:=c.key+8) (word:=word c.q.count) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ok15 (e.access _ (.inl ok15)).1 rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p15)) count put15 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.key+8,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [p15]; rfl
  have p16 : m16.regs.get? .x14 = some (slot c.state c.q) := by
    simp (disch := decide) only [m16,m15,m14,advance_other,store_other,advance_known,redirected,proceeded]
  have ok16 : c.readable (slot c.state c.q+96) 8 := .inl ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  let m17 := advanceRegister c.base 16 m16 .x16 (GSAlloc.link c.q.tail)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=slot c.state c.q) (a:=slot c.state c.q+96) (word:=GSAlloc.link c.q.tail) e
    (.Regidx 14) (.Regidx 16) 96 .x16 id rfl ok16 (e.access _ (.inl ok16)).1 rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p16)) tail put16 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (slot c.state c.q+96,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x14).map (fun x => (x + (96#64),8))) = _
    rw [p16]; rfl
  have p17 : m17.regs.get? .x14 = some (slot c.state c.q) := by
    simp (disch := decide) only [m17,m16,m15,m14,advance_other,store_other,advance_known,redirected,proceeded]
  have ok17 : c.readable (slot c.state c.q+104) 8 := .inl ⟨rfl,.inr (.inr (.inr (.inr (.inr rfl))))⟩
  let m18 := advanceRegister c.base 17 m17 .x17 (word c.q.pending)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=slot c.state c.q) (a:=slot c.state c.q+104) (word:=word c.q.pending) e
    (.Regidx 14) (.Regidx 17) 104 .x17 id rfl ok17 (e.access _ (.inl ok17)).1 rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p17)) total put17 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (slot c.state c.q+104,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x14).map (fun x => (x + (104#64),8))) = _
    rw [p17]; rfl
  have add18 := Observed.RISCV64.execute_addi (prepared c.base 18 m18) _
    (.Regidx 0) (.Regidx 5) (-1) (0) rfl (put5 _ _)
  let m19 := advanceRegister c.base 18 m18 .x5 (-1#64)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x5 (-1#64) rfl (by decide) rfl add18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have v : m19.regs.get? .x16 = some (GSAlloc.link c.q.tail) := by
    simp (disch := decide) only [m19,m18,m17,advance_other,advance_known]
  have test := branch19 e l19 v (advance_known _ _ _ _ _ (by decide))
  dsimp only at test
  by_cases empty : c.q.tail = none
  · rw [if_neg (show ¬GSAlloc.link c.q.tail ≠ -1 from by rw [empty]; exact fun h => h rfl)] at test
    obtain ⟨h19,l20⟩ := l19.fall (j:=20) e rfl test
    let m20 := proceed c.base 19 m19
    have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
    rw [if_pos empty]
    refine ⟨m20,r13 (r14 (r15 (r16 (r17 (r18 (r19 (.done _))))))),l20,?_,?_,?_,?_,?_,?_,?_,?_,mem⟩
    all_goals simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,proceeded,advance_other,advance_known,sp,base,source,off]
  have valid : GSAlloc.link c.q.tail ≠ -1 := by
    cases z : c.q.tail with
    | none => contradiction
    | some x => exact tailNotNil e.valid z
  rw [if_pos valid] at test
  obtain ⟨h19,l22⟩ := l19.taken (j:=22) e test
  let m22 := redirect c.base 19 22 m19
  have r19 : Recorded c (event c.base 19) m19 m22 := h19.recorded rfl
  rw [if_neg empty]
  refine ⟨m22,r13 (r14 (r15 (r16 (r17 (r18 (r19 (.done _))))))),l22,?_,?_,?_,?_,?_,?_,?_,?_,mem⟩
  all_goals simp (disch := decide) only [m22,m19,m18,m17,m16,m15,m14,m13,redirected,advance_other,advance_known,sp,base,source,off]

end Libp2p.StreamQueue.RISCV64
