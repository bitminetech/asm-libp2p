import Proofs.GSPushRISCV64Tag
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




theorem runFlags (e : Boundary c p s) (h : Probe c p s t 8) (peer : t.regs.get? .x5 = some c.record) :
    ∃ u, Segment c.base c.caller t (flagsPhase c) u ∧
      Probe c p s u (if c.q.flags &&& 2#64 = 0 then 38 else 11) ∧ u.regs.get? .x5 = some c.record := by
  let m8 := t
  obtain ⟨l8,st,arg,sp,mem⟩ := h
  have data := fields e mem
  have p8 : m8.regs.get? .x5 = some (c.record) := peer
  have ok8 : c.readable (c.record+72) 8 := ⟨rfl,(.inr (.inr (.inr (peerCell e.valid c.state 72 (by decide) (by decide)))))⟩
  let m9 := advanceRegister c.base 8 m8 .x6 (c.q.flags)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.record) (a:=c.record+72) (word:=c.q.flags) e
    (.Regidx 5) (.Regidx 6) 72 .x6 id rfl ok8 (alignRead e ok8) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans p8)) data.flags put6 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.record+72,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x5).map (fun x => (x + (72#64),8))) = _
    rw [p8]; rfl
  have v9 : m9.regs.get? .x6 = some (c.q.flags) := by
    simp (disch := decide) only [m9,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have mask := ShellSize.RISCV64.execute_andi (prepared c.base 9 m9) _ (.Regidx 6) (.Regidx 6) 2 c.q.flags
    (reg6 _ _ ((prepare_read (by decide)).trans v9)) (put6 _ _)
  let m10 := advanceRegister c.base 9 m9 .x6 (c.q.flags &&& 2#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x6 (c.q.flags &&& 2#64) rfl (by decide) rfl mask
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have v10 : m10.regs.get? .x6 = some (c.q.flags &&& 2#64) := by
    simp (disch := decide) only [m10,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  let m11 := go c.base 10 38 m10 (c.q.flags &&& 2#64 = 0)
  obtain ⟨h10,l11⟩ := l10.choose (j:=38) (k:=11) e rfl (c.q.flags &&& 2#64 = 0)
    (branch10 e l10 v10)
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  refine ⟨m11,r8 ( r9 ( r10 ( .done _))),⟨l11,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (disch := decide) only [m11,m10,m9,m8,
    go_other,go_mem,advance_other,store_other,advance_known,st,arg,sp,peer]
  exact mem

theorem runPeer (e : Boundary c p s) (h : Probe c p s t 11) (peer : t.regs.get? .x5 = some c.record) :
    ∃ u, Segment c.base c.caller t (peerPhase c) u ∧
      Probe c p s u (if c.q.outbound = -1 then 38 else 14) ∧
      u.regs.get? .x6 = some c.q.outbound ∧ u.regs.get? .x7 = some (-1) := by
  let m11 := t
  obtain ⟨l11,st,arg,sp,mem⟩ := h
  have data := fields e mem
  have p11 : m11.regs.get? .x5 = some (c.record) := peer
  have ok11 : c.readable (c.record+80) 8 := ⟨rfl,(.inr (.inr (.inr (peerCell e.valid c.state 80 (by decide) (by decide)))))⟩
  let m12 := advanceRegister c.base 11 m11 .x6 (c.q.outbound)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.record) (a:=c.record+80) (word:=c.q.outbound) e
    (.Regidx 5) (.Regidx 6) 80 .x6 id rfl ok11 (alignRead e ok11) rfl
    (reg5 _ _ ((prepare_read (by decide)).trans p11)) data.outbound put6 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.record+80,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x5).map (fun x => (x + (80#64),8))) = _
    rw [p11]; rfl
  have add12 := Observed.RISCV64.execute_addi (prepared c.base 12 m12) _
    (.Regidx 0) (.Regidx 7) (-1) (0) rfl (put7 _ _)
  let m13 := advanceRegister c.base 12 m12 .x7 (-1)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x7 (-1) rfl (by decide) rfl add12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have a13 : m13.regs.get? .x6 = some (c.q.outbound) := by
    simp (disch := decide) only [m13,m12,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have b13 : m13.regs.get? .x7 = some (-1) := by
    simp (disch := decide) only [m13,m12,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  let m14 := go c.base 13 38 m13 (c.q.outbound = -1)
  obtain ⟨h13,l14⟩ := l13.choose (j:=38) (k:=14) e rfl (c.q.outbound = -1)
    (branch13 e l13 a13 b13)
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  refine ⟨m14,r11 ( r12 ( r13 ( .done _))),⟨l14,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (disch := decide) only [m14,m13,m12,m11,
    go_other,go_mem,advance_other,store_other,advance_known,st,arg,sp]
  exact mem
end Libp2p.GSPush.RISCV64
