import Proofs.GSPushRISCV64Peer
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




def Selected (c : Call) (u : Machine) :=
  u.regs.get? .x28 = some (stream c.state c.q) ∧ u.regs.get? .x29 = some c.q.queued ∧
  u.regs.get? .x7 = some (-1)

theorem runSize (e : Boundary c p s) (h : Probe c p s t 14)
    (idSlot : t.regs.get? .x6 = some c.q.outbound) (last : t.regs.get? .x7 = some (-1))
    (v : ready c.q) :
    ∃ u, Segment c.base c.caller t (sizePhase c) u ∧
      Probe c p s u (if c.q.limit < c.q.queued then 38 else 22) ∧ Selected c u := by
  let m14 := t
  obtain ⟨l14,st,arg,sp,mem⟩ := h
  have data := fields e mem
  have p14 : m14.regs.get? .x10 = some (c.state) := st
  have ok14 : c.readable (c.state+1312) 8 := ⟨rfl,(.inr (.inr (.inr (headerCell e.valid c.state 1312 (by decide) (by decide)))))⟩
  let m15 := advanceRegister c.base 14 m14 .x28 (word c.q.table)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.state) (a:=c.state+1312) (word:=word c.q.table) e
    (.Regidx 10) (.Regidx 28) 1312 .x28 id rfl ok14 (alignRead e ok14) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p14)) (data.table v) put28 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.state+1312,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x10).map (fun x => (x + (1312#64),8))) = _
    rw [p14]; rfl
  have add15 := Observed.RISCV64.execute_addi (prepared c.base 15 m15) _
    (.Regidx 0) (.Regidx 29) (368) (0) rfl (put29 _ _)
  let m16 := advanceRegister c.base 15 m15 .x29 (368)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x29 (368) rfl (by decide) rfl add15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have lhs : m16.regs.get? .x6 = some (c.q.outbound) := by
    simp (disch := decide) only [m16,m15,m14,go_other,proceeded,redirected,advance_other,store_other,advance_known,idSlot]
  have rhs : m16.regs.get? .x29 = some (368) := by
    simp (disch := decide) only [m16,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have mul := ShellSize.RISCV64.execute_multiply (prepared c.base 16 m16)
    (.Regidx 6) (.Regidx 29) (.Regidx 6) _ _ _
    (reg6 _ _ ((prepare_read (by decide)).trans lhs))
    (reg29 _ _ ((prepare_read (by decide)).trans rhs)) (put6 _ _)
  let m17 := advanceRegister c.base 16 m16 .x6 (c.q.outbound * 368)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x6 (c.q.outbound * 368) rfl (by decide) rfl mul
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have a17 : m17.regs.get? .x28 = some (word c.q.table) := by
    simp (disch := decide) only [m17,m16,m15,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have b17 : m17.regs.get? .x6 = some (c.q.outbound * 368) := by
    simp (disch := decide) only [m17,m16,m15,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have add17 := Observed.RISCV64.execute_add (prepared c.base 17 m17) _
    (.Regidx 6) (.Regidx 28) (.Regidx 28) (word c.q.table) (c.q.outbound * 368)
    (reg28 _ _ ((prepare_read (by decide)).trans a17))
    (reg6 _ _ ((prepare_read (by decide)).trans b17)) (put28 _ _)
  rw [slotAddr] at add17
  let m18 := advanceRegister c.base 17 m17 .x28 (word (slot c.q))
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x28 (word (slot c.q)) rfl (by decide) rfl add17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have a18 : m18.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,go_other,proceeded,redirected,advance_other,store_other,advance_known,st]
  have b18 : m18.regs.get? .x28 = some (word (slot c.q)) := by
    simp (disch := decide) only [m18,m17,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have add18 := Observed.RISCV64.execute_add (prepared c.base 18 m18) _
    (.Regidx 28) (.Regidx 10) (.Regidx 28) (c.state) (word (slot c.q))
    (reg10 _ _ ((prepare_read (by decide)).trans a18))
    (reg28 _ _ ((prepare_read (by decide)).trans b18)) (put28 _ _)
  let m19 := advanceRegister c.base 18 m18 .x28 (stream c.state c.q)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x28 (stream c.state c.q) rfl (by decide) rfl add18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have p19 : m19.regs.get? .x28 = some (stream c.state c.q) := by
    simp (disch := decide) only [m19,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have ok19 : c.readable (stream c.state c.q+104) 8 := ⟨rfl,(.inr (.inr (.inr (streamCell e.valid v c.state 104 (by decide) (by decide)))))⟩
  let m20 := advanceRegister c.base 19 m19 .x29 (c.q.queued)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=stream c.state c.q) (a:=stream c.state c.q+104) (word:=c.q.queued) e
    (.Regidx 28) (.Regidx 29) 104 .x29 id rfl ok19 (alignRead e ok19) rfl
    (reg28 _ _ ((prepare_read (by decide)).trans p19)) (data.queued v) put29 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (stream c.state c.q+104,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x28).map (fun x => (x + (104#64),8))) = _
    rw [p19]; rfl
  have p20 : m20.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,go_other,proceeded,redirected,advance_other,store_other,advance_known,st]
  have ok20 : c.readable (c.state+720) 8 := ⟨rfl,(.inr (.inr (.inr (headerCell e.valid c.state 720 (by decide) (by decide)))))⟩
  let m21 := advanceRegister c.base 20 m20 .x30 (c.q.limit)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.state) (a:=c.state+720) (word:=c.q.limit) e
    (.Regidx 10) (.Regidx 30) 720 .x30 id rfl ok20 (alignRead e ok20) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p20)) (data.limit v) put30 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.state+720,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x10).map (fun x => (x + (720#64),8))) = _
    rw [p20]; rfl
  have a21 : m21.regs.get? .x30 = some (c.q.limit) := by
    simp (disch := decide) only [m21,m20,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have b21 : m21.regs.get? .x29 = some (c.q.queued) := by
    simp (disch := decide) only [m21,m20,m19,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  let m22 := go c.base 21 38 m21 (c.q.limit < c.q.queued)
  obtain ⟨h21,l22⟩ := l21.choose (j:=38) (k:=22) e rfl (c.q.limit < c.q.queued)
    (branch21 e l21 a21 b21)
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  refine ⟨m22,r14 ( r15 ( r16 ( r17 ( r18 ( r19 ( r20 ( r21 ( .done _)))))))),⟨l22,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,
    go_other,go_mem,advance_other,store_other,advance_known,st,arg,sp,last,Selected,and_self]
  exact mem
end Libp2p.GSPush.RISCV64
