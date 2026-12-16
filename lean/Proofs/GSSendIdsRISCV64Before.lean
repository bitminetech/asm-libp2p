import Proofs.GSSendIdsRISCV64Resume
import Proofs.GSSendIdsRISCV64Measure
noncomputable section
namespace Libp2p.GSSendIds.RISCV64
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



theorem reserveRun (e : Boundary c p s)
    (h : Counting c.input c p s t 12 0 (rpc c.q).length (buffered c p s)) :
    ∃ u, Segment c.base c.caller t (reservePhase c) u ∧ ReserveArgs c p s u := by
  let m12 := t
  obtain ⟨l12,state,arg,sp,xreg,areg,mem⟩ := h
  have ptr12 : m12.regs.get? .x11 = some c.input := arg
  have src12 : m12.regs.get? .x13 = some ((rpc c.q).length) := areg
  have ok12 : c.writable (c.input+16) := w16 c
  let m13 := storeAdvanced p c.base 12 m12 (c.input+16) ((rpc c.q).length)
  obtain ⟨h12,l13⟩ := l12.store (j:=13) (word:=(rpc c.q).length) (ptr:=c.input) (a:=c.input+16) e
    (.Regidx 13) (.Regidx 11) 16 rfl ok12 (alignWrite e ok12) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr12))
    (reg13 _ _ ((prepare_read (by decide)).trans src12)) rfl
  have r12 : Recorded c (event c.base 12 (some (c.input+16,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x11).map (fun x => (x + (16#64),8))) = _
    rw [ptr12]; rfl
  have add13 := Observed.RISCV64.execute_addi (prepared c.base 13 m13) _
    (.Regidx 0) (.Regidx 12) (3) (0) rfl (put12 _ _)
  let m14 := advanceRegister c.base 13 m13 .x12 (3)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x12 (3) rfl (by decide) rfl add13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have ptr14 : m14.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m14,m13,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m12,arg]
  have src14 : m14.regs.get? .x12 = some (3) := advance_known _ _ _ _ _ (by decide)
  have ok14 : c.writable (c.input+24) := w24 c
  let m15 := storeAdvanced p c.base 14 m14 (c.input+24) (3)
  obtain ⟨h14,l15⟩ := l14.store (j:=15) (word:=3) (ptr:=c.input) (a:=c.input+24) e
    (.Regidx 12) (.Regidx 11) 24 rfl ok14 (alignWrite e ok14) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr14))
    (reg12 _ _ ((prepare_read (by decide)).trans src14)) rfl
  have r14 : Recorded c (event c.base 14 (some (c.input+24,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x11).map (fun x => (x + (24#64),8))) = _
    rw [ptr14]; rfl
  obtain ⟨call,st⟩ := transferReserve e l15
  have r15 : Recorded c (event c.base 15) m15 (enterReserve c.base m15) := call.recorded rfl
  refine ⟨_,r12 ( r13 ( r14 ( r15 ( .done _)))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [savedEq,sized]
    exact storeEq (storeEq mem (c.input+16) (rpc c.q).length p) (c.input+24) 3 p
  · rw [enterReserve,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkReserve _)
  all_goals simp (disch := decide) only [enterReserve_other,m15,m14,m13,m12,advance_other,store_other,advance_known,sp,state,arg]

theorem beforeRun (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (before c) t ∧ ReserveArgs c p s t := by
  obtain ⟨_,a,h⟩ := beginHeader e
  obtain ⟨_,b,g⟩ := measureRun e h
  obtain ⟨u,p2,h2⟩ := reserveRun e g
  exact ⟨u,(a.append b).append p2,h2⟩

end Libp2p.GSSendIds.RISCV64
