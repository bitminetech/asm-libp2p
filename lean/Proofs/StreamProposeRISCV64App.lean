import Proofs.StreamProposeRISCV64Start
noncomputable section
namespace Libp2p.StreamPropose.RISCV64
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

open StreamQueue (Bytes Clear)

theorem appFirst (e : Boundary c p s) (side : c.q.proposals ≠ 0) (h : Initial c p s t) :
    ∃ z, Segment c.base c.caller t (appTrace c) z ∧ Stable p s z ∧ AppArgs c p s z := by
  let m19 := t
  obtain ⟨l19,sp,state,stream,list,mem⟩ := h
  rw [if_neg side] at l19
  have f19 : Frame p c.localBytes s m19 := (pairFrame e).change mem
  have p19 : m19.regs.get? .x6 = some (c.stream) := stream
  have ok19 : c.readable (c.stream+304) 8 := ⟨rfl,(.inr (.inr (.inr rfl)))⟩
  let m20 := advanceRegister c.base 19 m19 .x28 (word c.q.index)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.stream) (a:=c.stream+304) (word:=word c.q.index) e
    (.Regidx 6) (.Regidx 28) 304 .x28 id rfl ok19 (e.access _ (.inl ok19)).1 rfl
    (reg6 _ _ ((prepare_read (by decide)).trans p19)) ((f19.wordEq e.indexApart).trans e.data.2.2.1) put28 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.stream+304,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x6).map (fun x => (x + (304#64),8))) = _
    rw [p19]; rfl
  have add20 := Observed.RISCV64.execute_addi (prepared c.base 20 m20) _
    (.Regidx 0) (.Regidx 29) (136) (0) rfl (put29 _ _)
  let m21 := advanceRegister c.base 20 m20 .x29 (136)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x29 (136) rfl (by decide) rfl add20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have lhs : m21.regs.get? .x28 = some (word c.q.index) := by
    simp (disch := decide) only [m21,m20,advance_other,advance_known]
  have rhs : m21.regs.get? .x29 = some 136 := advance_known _ _ _ _ _ (by decide)
  have ex21 := ShellSize.RISCV64.execute_multiply (prepared c.base 21 m21)
    (.Regidx 28) (.Regidx 29) (.Regidx 28) _ _ _
    (reg28 _ _ ((prepare_read (by decide)).trans lhs))
    (reg29 _ _ ((prepare_read (by decide)).trans rhs)) (put28 _ _)
  let m22 := advanceRegister c.base 21 m21 .x28 (word c.q.index * 136)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x28 (word c.q.index * 136) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have a22 : m22.regs.get? .x7 = some (word c.q.proposals) := by
    simp (disch := decide) only [m22,m21,m20,m19,advance_other,list]
  have b22 : m22.regs.get? .x28 = some (word c.q.index * 136) := advance_known _ _ _ _ _ (by decide)
  have add22 := Observed.RISCV64.execute_add (prepared c.base 22 m22) _
    (.Regidx 28) (.Regidx 7) (.Regidx 7) (word c.q.proposals) (word c.q.index*136)
    (reg7 _ _ ((prepare_read (by decide)).trans a22))
    (reg28 _ _ ((prepare_read (by decide)).trans b22)) (put7 _ _)
  have idx : word c.q.proposals + word c.q.index*136 = word c.q.entry := by
    rw [BitVec.add_comm]
    simp only [word,Request.entry,BitVec.ofNat_add,BitVec.ofNat_mul]
    rfl
  rw [idx] at add22
  let m23 := advanceRegister c.base 22 m22 .x7 (word c.q.entry)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x7 (word c.q.entry) rfl (by decide) rfl add22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have v23 : m23.regs.get? .x7 = some (word c.q.entry) := advance_known _ _ _ _ _ (by decide)
  have p23 : m23.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m23,m22,m21,m20,advance_other,store_other,advance_known,m19,sp]
  have ok23 : c.writable (c.frame+32) := (.inr (.inr (.inr (.inl rfl))))
  let m24 := storeAdvanced p c.base 23 m23 (c.frame+32) (word c.q.entry)
  obtain ⟨h23,st24⟩ := l23.store (ptr:=c.frame) (a:=c.frame+32) (word:=word c.q.entry) e
    (.Regidx 7) (.Regidx 2) 32 rfl ok23 (e.access _ (.inr ok23)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p23)) (reg7 _ _ ((prepare_read (by decide)).trans v23))
  have f24 : Frame p c.localBytes s m24 :=
    f19.trans (stackFrame (v:=word c.q.entry) e ok23 m23)
  have l24 : Live c p s m24 24 :=
    ⟨st24,f24.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 23 24 rfl))⟩
  have r23 : Recorded c (event c.base 23 (some (c.frame+32,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map (fun x => (x + 32#64,8))) = _
    rw [p23]; rfl
  have a24 : m24.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m24,advance_other,store_other,advance_known,p23]
  have add24 := Observed.RISCV64.execute_addi (prepared c.base 24 m24) _
    (.Regidx 2) (.Regidx 11) (24) (c.frame) (read_x2 _ _ ((prepare_read (by decide)).trans a24)) (put11 _ _)
  let m25 := advanceRegister c.base 24 m24 .x11 (c.frame+24)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x11 (c.frame+24) rfl (by decide) rfl add24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have next : sequentialTarget c.base 25 = c.app.caller := by
    change c.base + 100#64 + 4#64 = c.base + 104#64
    rw [BitVec.add_assoc]; rfl
  have dest : sitePC c.base 25 + (268#21).signExtend 64 = c.app.base := by
    change c.base + 100#64 + (268#64) = c.base + 368#64
    rw [BitVec.add_assoc]; rfl
  let final := jumped c.base 25 m25 c.app.caller c.app.base
  obtain ⟨h25,st,pc,lr⟩ := l25.call e (268) _ _ rfl next dest e.appEven
  have r25 : Recorded c (event c.base 25) m25 final := h25.recorded rfl
  have finalMem : final.mem = (application c p s).mem := storeEq (show m23.mem = (pair c p s).mem from mem)
  refine ⟨final, r19 ( r20 ( r21 ( r22 ( r23 ( r24 ( r25 ( .done _))))))),st,pc,lr,?_,?_,?_,finalMem⟩
  all_goals simp (disch := decide) only [final,m25,m24,m23,m22,m21,m20,m19,advance_known,jumped_read,advance_other,store_other,sp,state]
end Libp2p.StreamPropose.RISCV64
