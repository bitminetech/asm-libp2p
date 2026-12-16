import Proofs.GSSendExtRISCV64Transfer
noncomputable section
namespace Libp2p.GSSendExt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem reserveRun (e : Boundary c p s) (h : Ready c p s t 6 (spills c p s))
    (state : t.regs.get? .x10 = some c.state) (arg : t.regs.get? .x11 = some c.input) :
    ∃ u, Segment c.base c.caller t (reservePhase c) u ∧ ReserveArgs c p s u := by
  let m6 := t
  obtain ⟨l6,sp,mem⟩ := h
  have add6 := Observed.RISCV64.execute_addi (prepared c.base 6 m6) _
    (.Regidx 0) (.Regidx 12) (4) (0) rfl (put12 _ _)
  let m7 := advanceRegister c.base 6 m6 .x12 (4)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x12 (4) rfl (by decide) rfl add6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have ptr7 : m7.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m7,m6,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,arg]
  have src7 : m7.regs.get? .x12 = some (4) := by
    simp (disch := decide) only [m7,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have ok7 : c.writable (c.input+16) := w16 c
  let m8 := storeAdvanced p c.base 7 m7 (c.input+16) (4)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (word:=4) (ptr:=c.input) (a:=c.input+16) e
    (.Regidx 12) (.Regidx 11) 16 rfl ok7 (alignWrite e ok7) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr7))
    (reg12 _ _ ((prepare_read (by decide)).trans src7)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.input+16,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x11).map (fun x => (x + (16#64),8))) = _
    rw [ptr7]; rfl
  have add8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _
    (.Regidx 0) (.Regidx 12) (3) (0) rfl (put12 _ _)
  let m9 := advanceRegister c.base 8 m8 .x12 (3)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x12 (3) rfl (by decide) rfl add8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have ptr9 : m9.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m9,m8,m7,m6,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,arg]
  have src9 : m9.regs.get? .x12 = some (3) := by
    simp (disch := decide) only [m9,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known]
  have ok9 : c.writable (c.input+24) := w24 c
  let m10 := storeAdvanced p c.base 9 m9 (c.input+24) (3)
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (word:=3) (ptr:=c.input) (a:=c.input+24) e
    (.Regidx 12) (.Regidx 11) 24 rfl ok9 (alignWrite e ok9) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr9))
    (reg12 _ _ ((prepare_read (by decide)).trans src9)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.input+24,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x11).map (fun x => (x + (24#64),8))) = _
    rw [ptr9]; rfl

  obtain ⟨call,st⟩ := transferReserve e l10
  have r10 : Recorded c (event c.base 10) m10 (enterReserve c.base m10) := call.recorded rfl
  refine ⟨_,r6 ( r7 ( r8 ( r9 ( r10 ( .done _))))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [savedEq,buffered]
    exact storeEq (storeEq mem (c.input+16) 4 p) (c.input+24) 3 p
  · rw [enterReserve,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkReserve _)
  all_goals simp (disch := decide) only [enterReserve_other,m10,m9,m8,m7,m6,advance_other,store_other,sp,state,arg]

end Libp2p.GSSendExt.RISCV64
