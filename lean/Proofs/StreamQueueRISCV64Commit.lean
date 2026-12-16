import Proofs.StreamQueueRISCV64Attach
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
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



def linked (c : Call) (p : Mapping) (s : Machine) :=
  enqueue (storeWord p) c.state c.q (postAlloc c p s)

structure Held (c : Call) (p : Mapping) (s t : Machine) (i : Fin 41) (a d v : Word) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some c.frame
  src : t.regs.get? .x12 = some a
  cur : t.regs.get? .x13 = some d
  val : t.regs.get? .x15 = some v
  delta : Frame p c.changed (postAlloc c p s) t

theorem commit (e : Boundary c p s) (nz : c.q.offset ≠ 0) (h : Prepared c p s t) :
    ∃ u, Segment c.base c.caller t (commitTrace c) u ∧
      Held c p s u 29 c.src (dst c.state c.q) (word c.q.count) ∧ u.mem = (linked c p s).mem := by
  obtain ⟨l24,sp,base,source,off,row,len,total,mem,f24⟩ := h
  let m24 := t
  have p24 : m24.regs.get? .x14 = some (slot c.state c.q) := row
  have v24 : m24.regs.get? .x13 = some (c.q.offset) := off
  have ok24 : c.writable (slot c.state c.q+96) := .inr ⟨nz,.inr (.inl rfl)⟩
  let m25 := storeAdvanced p c.base 24 m24 (slot c.state c.q+96) (c.q.offset)
  obtain ⟨h24,st25⟩ := l24.store (ptr:=slot c.state c.q) (a:=slot c.state c.q+96) (word:=c.q.offset) e
    (.Regidx 13) (.Regidx 14) 96 rfl ok24 (e.access _ (.inr ok24)).1 rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p24)) (reg13 _ _ ((prepare_read (by decide)).trans v24))
  have f25 : Frame p c.changed (postAlloc c p s) m25 :=
    f24.trans ((writeFrame (v:=c.q.offset) e ok24 m24).weaken (fun _ h => .inr ⟨nz,.inr (.inl h)⟩))
  have l25 : Live c p s m25 25 :=
    ⟨st25,(withPrior e f25).loaded e (fun _ h => h),(read_put _ _ _).trans (congrArg some (pc_next c.base 24 25 rfl))⟩
  have r24 : Recorded c (event c.base 24 (some (slot c.state c.q+96,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x14).map (fun x => (x + 96#64,8))) = _
    rw [p24]; rfl
  have prev : m25.regs.get? .x17 = some (word c.q.pending) := by
    simp (disch := decide) only [m25,m24,advance_other,store_other,advance_known,redirected,proceeded,total]
  have size : m25.regs.get? .x15 = some (word c.q.count) := by
    simp (disch := decide) only [m25,m24,advance_other,store_other,advance_known,redirected,proceeded,len]
  have add25 := Observed.RISCV64.execute_add (prepared c.base 25 m25) _
    (.Regidx 15) (.Regidx 17) (.Regidx 17) (word c.q.pending) (word c.q.count)
    (reg17 _ _ ((prepare_read (by decide)).trans prev))
    (reg15 _ _ ((prepare_read (by decide)).trans size)) (put17 _ _)
  rw [show word c.q.pending + word c.q.count = word (c.q.pending+c.q.count) from (BitVec.ofNat_add ..).symm] at add25
  let m26 := advanceRegister c.base 25 m25 .x17 (word (c.q.pending+c.q.count))
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x17 (word (c.q.pending+c.q.count)) rfl (by decide) rfl add25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have f26 : Frame p c.changed (postAlloc c p s) m26 := f25.change rfl
  have p26 : m26.regs.get? .x14 = some (slot c.state c.q) := by
    simp (disch := decide) only [m26,m25,m24,advance_other,store_other,advance_known,redirected,proceeded,row]
  have v26 : m26.regs.get? .x17 = some (word (c.q.pending+c.q.count)) := advance_known _ _ _ _ _ (by decide)
  have ok26 : c.writable (slot c.state c.q+104) := .inr ⟨nz,.inr (.inr rfl)⟩
  let m27 := storeAdvanced p c.base 26 m26 (slot c.state c.q+104) (word (c.q.pending+c.q.count))
  obtain ⟨h26,st27⟩ := l26.store (ptr:=slot c.state c.q) (a:=slot c.state c.q+104) (word:=word (c.q.pending+c.q.count)) e
    (.Regidx 17) (.Regidx 14) 104 rfl ok26 (e.access _ (.inr ok26)).1 rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p26)) (reg17 _ _ ((prepare_read (by decide)).trans v26))
  have f27 : Frame p c.changed (postAlloc c p s) m27 :=
    f26.trans ((writeFrame (v:=word (c.q.pending+c.q.count)) e ok26 m26).weaken (fun _ h => .inr ⟨nz,.inr (.inr (.inl h))⟩))
  have l27 : Live c p s m27 27 :=
    ⟨st27,(withPrior e f27).loaded e (fun _ h => h),(read_put _ _ _).trans (congrArg some (pc_next c.base 26 27 rfl))⟩
  have r26 : Recorded c (event c.base 26 (some (slot c.state c.q+104,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x14).map (fun x => (x + 104#64,8))) = _
    rw [p26]; rfl
  have state : m27.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m27,m26,m25,m24,advance_other,store_other,advance_known,redirected,proceeded,base]
  have chunk : m27.regs.get? .x13 = some c.q.offset := by
    simp (disch := decide) only [m27,m26,m25,m24,advance_other,store_other,advance_known,redirected,proceeded,off]
  have add27 := Observed.RISCV64.execute_add (prepared c.base 27 m27) _
    (.Regidx 13) (.Regidx 10) (.Regidx 13) (c.state) (c.q.offset)
    (reg10 _ _ ((prepare_read (by decide)).trans state))
    (reg13 _ _ ((prepare_read (by decide)).trans chunk)) (put13 _ _)
  let m28 := advanceRegister c.base 27 m27 .x13 (c.state+c.q.offset)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x13 (c.state+c.q.offset) rfl (by decide) rfl add27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have payload : m28.regs.get? .x13 = some (c.state+c.q.offset) := advance_known _ _ _ _ _ (by decide)
  have add28 := Observed.RISCV64.execute_addi (prepared c.base 28 m28) _
    (.Regidx 13) (.Regidx 13) (24) (c.state+c.q.offset) (reg13 _ _ ((prepare_read (by decide)).trans payload)) (put13 _ _)
  let m29 := advanceRegister c.base 28 m28 .x13 (dst c.state c.q)
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x13 (dst c.state c.q) rfl (by decide) rfl add28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl

  have m1 : m25.mem = (storeWord p (marked c p s) (slot c.state c.q+96) c.q.offset).mem := storeEq (a:=slot c.state c.q+96) (v:=c.q.offset) (p:=p) mem
  have m2 : m29.mem = (linked c p s).mem := by
    unfold linked enqueue
    exact storeEq (a:=slot c.state c.q+104) (v:=word (c.q.pending+c.q.count)) (p:=p) (t:=m25) m1
  refine ⟨m29,r24 (r25 (r26 (r27 (r28 (.done _))))),⟨l29,?_,?_,?_,?_,f27.change rfl⟩,m2⟩
  all_goals simp (disch := decide) only [m29,m28,m27,m26,m25,m24,advance_other,advance_known,store_other,sp,source,len]

end Libp2p.StreamQueue.RISCV64
