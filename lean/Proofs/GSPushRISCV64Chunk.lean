import Proofs.GSPushRISCV64Gates
noncomputable section
namespace Libp2p.GSPush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 reg31 put31 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




def Loaded (c : Call) (u : Machine) (x : Word) :=
  u.regs.get? .x28 = some (stream c.state c.q) ∧ u.regs.get? .x29 = some (c.q.queued+c.q.length) ∧
  u.regs.get? .x30 = some c.q.heap.offset ∧ u.regs.get? .x5 = some x

theorem chunkData (e : Boundary c p s) (ok : accept c.q) (h : Probe c p s t 22)
    (sel : Selected c t) :
    ∃ u, Segment c.base c.caller t (chunkPhase c) u ∧
      Probe c p s u (if c.q.tail = -1 then 30 else 28) ∧ Loaded c u c.q.tail := by
  let m22 := t
  obtain ⟨l22,st,arg,sp,mem⟩ := h
  have data := fields e mem
  obtain ⟨streamPtr,qu,last⟩ := sel
  have p22 : m22.regs.get? .x11 = some (c.input) := arg
  have ok22 : c.readable (c.input) 8 := ⟨rfl,(.inl rfl)⟩
  let m23 := advanceRegister c.base 22 m22 .x30 (c.q.heap.offset)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.input) (a:=c.input) (word:=c.q.heap.offset) e
    (.Regidx 11) (.Regidx 30) 0 .x30 id rfl ok22 (alignRead e ok22) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans p22)) data.heap.1 put30 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.input,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map (fun x => (x + (0#64),8))) = _
    rw [p22]; simp only [Option.map_some,BitVec.add_zero]
  have a23 : m23.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m23,m22,go_other,proceeded,redirected,advance_other,store_other,advance_known,st]
  have b23 : m23.regs.get? .x30 = some (c.q.heap.offset) := by
    simp (disch := decide) only [m23,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have add23 := Observed.RISCV64.execute_add (prepared c.base 23 m23) _
    (.Regidx 30) (.Regidx 10) (.Regidx 31) (c.state) (c.q.heap.offset)
    (reg10 _ _ ((prepare_read (by decide)).trans a23))
    (reg30 _ _ ((prepare_read (by decide)).trans b23)) (put31 _ _)
  let m24 := advanceRegister c.base 23 m23 .x31 (chunk c.state c.q)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x31 (chunk c.state c.q) rfl (by decide) rfl add23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have p24 : m24.regs.get? .x31 = some (chunk c.state c.q) := by
    simp (disch := decide) only [m24,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have ok24 : c.readable (chunk c.state c.q+8) 8 := ⟨rfl,(.inr (.inr (.inr (chunkCell e.valid c.state))))⟩
  let m25 := advanceRegister c.base 24 m24 .x31 (c.q.length)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=chunk c.state c.q) (a:=chunk c.state c.q+8) (word:=c.q.length) e
    (.Regidx 31) (.Regidx 31) 8 .x31 id rfl ok24 (alignRead e ok24) rfl
    (reg31 _ _ ((prepare_read (by decide)).trans p24)) (data.length ok) put31 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (chunk c.state c.q+8,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x31).map (fun x => (x + (8#64),8))) = _
    rw [p24]; rfl
  have a25 : m25.regs.get? .x29 = some (c.q.queued) := by
    simp (disch := decide) only [m25,m24,m23,m22,go_other,proceeded,redirected,advance_other,store_other,advance_known,qu]
  have b25 : m25.regs.get? .x31 = some (c.q.length) := by
    simp (disch := decide) only [m25,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have add25 := Observed.RISCV64.execute_add (prepared c.base 25 m25) _
    (.Regidx 31) (.Regidx 29) (.Regidx 29) (c.q.queued) (c.q.length)
    (reg29 _ _ ((prepare_read (by decide)).trans a25))
    (reg31 _ _ ((prepare_read (by decide)).trans b25)) (put29 _ _)
  let m26 := advanceRegister c.base 25 m25 .x29 (c.q.queued+c.q.length)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x29 (c.q.queued+c.q.length) rfl (by decide) rfl add25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have p26 : m26.regs.get? .x28 = some (stream c.state c.q) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,go_other,proceeded,redirected,advance_other,store_other,advance_known,streamPtr]
  have ok26 : c.readable (stream c.state c.q+96) 8 := ⟨rfl,(.inr (.inr (.inr (streamCell e.valid ok.1 c.state 96 (by decide) (by decide)))))⟩
  let m27 := advanceRegister c.base 26 m26 .x5 (c.q.tail)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=stream c.state c.q) (a:=stream c.state c.q+96) (word:=c.q.tail) e
    (.Regidx 28) (.Regidx 5) 96 .x5 id rfl ok26 (alignRead e ok26) rfl
    (reg28 _ _ ((prepare_read (by decide)).trans p26)) (data.tail ok) put5 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (stream c.state c.q+96,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x28).map (fun x => (x + (96#64),8))) = _
    rw [p26]; rfl
  have a27 : m27.regs.get? .x5 = some (c.q.tail) := by
    simp (disch := decide) only [m27,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have b27 : m27.regs.get? .x7 = some (-1) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,go_other,proceeded,redirected,advance_other,store_other,advance_known,last]
  let m28 := go c.base 27 30 m27 (c.q.tail = -1)
  obtain ⟨h27,l28⟩ := l27.choose (j:=30) (k:=28) e rfl (c.q.tail = -1)
    (branch27 e l27 a27 b27)
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  refine ⟨m28,r22 ( r23 ( r24 ( r25 ( r26 ( r27 ( .done _)))))),⟨l28,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,
    go_other,go_mem,advance_other,store_other,advance_known,st,arg,sp,streamPtr,Loaded,and_self]
  exact mem

theorem chooseLink (e : Boundary c p s)
    (h : Probe c p s t (if c.q.tail = -1 then 30 else 28)) (sel : Loaded c t c.q.tail) :
    ∃ u, Segment c.base c.caller t (if c.q.tail = -1 then emptyPhase c else fullPhase c) u ∧
      Probe c p s u 31 ∧ Loaded c u (link c.state c.q) := by
  obtain ⟨streamPtr,qu,ch,last⟩ := sel
  by_cases test : c.q.tail = -1
  · rw [if_pos test] at h ⊢
    let m30 := t
    obtain ⟨l30,st,arg,sp,mem⟩ := h
    have add30 := Observed.RISCV64.execute_addi (prepared c.base 30 m30) _
      (.Regidx 28) (.Regidx 5) (88) (stream c.state c.q) (reg28 _ _ ((prepare_read (by decide)).trans streamPtr)) (put5 _ _)
    let m31 := advanceRegister c.base 30 m30 .x5 (stream c.state c.q+88)
    obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x5 (stream c.state c.q+88) rfl (by decide) rfl add30
    have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
    refine ⟨m31,r30 ( .done _),⟨l31,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m31,m30,redirected,advance_other,
      advance_known,st,arg,sp,streamPtr,qu,ch,Loaded,and_self,link,if_pos test]
    exact mem
  · rw [if_neg test] at h ⊢
    let m28 := t
    obtain ⟨l28,st,arg,sp,mem⟩ := h
    have add28 := Observed.RISCV64.execute_add (prepared c.base 28 m28) _
      (.Regidx 5) (.Regidx 10) (.Regidx 5) (c.state) (c.q.tail)
      (reg10 _ _ ((prepare_read (by decide)).trans st))
      (reg5 _ _ ((prepare_read (by decide)).trans last)) (put5 _ _)
    let m29 := advanceRegister c.base 28 m28 .x5 (c.state+c.q.tail)
    obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x5 (c.state+c.q.tail) rfl (by decide) rfl add28
    have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
    let m31 := redirect c.base 29 31 m29
    obtain ⟨h29,l31⟩ := l29.taken (j:=31) e (branch29 e l29)
    have r29 : Recorded c (event c.base 29) m29 m31 := h29.recorded rfl
    refine ⟨m31,r28 ( r29 ( .done _)),⟨l31,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m31,m29,m28,redirected,advance_other,
      advance_known,st,arg,sp,streamPtr,qu,ch,Loaded,and_self,link,if_neg test]
    exact mem
end Libp2p.GSPush.RISCV64
