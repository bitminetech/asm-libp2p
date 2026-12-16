import Proofs.GSRpcRISCV64Held
noncomputable section
namespace Libp2p.GSRpc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem saveBodyRun (e : Boundary c p s) (h : Counting c p s t 9 0 (body c.q) (spills c p s)) :
    ∃ u, Segment c.base c.caller t (saveBody c) u ∧
      Counting c p s u 11 (body c.q) (body c.q) (buffered c p s) := by
  let m9 := t
  obtain ⟨l9,state,arg,sp,xreg,areg,mem⟩ := h
  have ptr9 : m9.regs.get? .x11 = some (c.input) := arg
  have src9 : m9.regs.get? .x13 = some (body c.q) := areg
  have ok9 : c.writable (c.input+32) := (.inr (.inl (.inr (.inr rfl))))
  let m10 := storeAdvanced p c.base 9 m9 (c.input+32) (body c.q)
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (word:=body c.q) (ptr:=c.input) (a:=c.input+32) e
    (.Regidx 13) (.Regidx 11) 32 rfl ok9 (alignWrite e ok9) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr9))
    (reg13 _ _ ((prepare_read (by decide)).trans src9)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.input+32,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x11).map (fun x => (x + (32#64),8))) = _
    rw [ptr9]; rfl
  have v10 : m10.regs.get? .x13 = some (body c.q) := by
    simp (disch := decide) only [m10,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m9,state,arg,sp,xreg,areg]
  have add10 := Observed.RISCV64.execute_addi (prepared c.base 10 m10) _
    (.Regidx 13) (.Regidx 12) (0) (body c.q) (reg13 _ _ ((prepare_read (by decide)).trans v10)) (put12 _ _)
  rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl,BitVec.add_zero] at add10
  let m11 := advanceRegister c.base 10 m10 .x12 (body c.q)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x12 (body c.q) rfl (by decide) rfl add10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  refine ⟨m11,r9 ( r10 ( .done _)),⟨l11,?_, ?_, ?_, ?_, ?_, storeEq mem _ _ p⟩⟩
  all_goals simp (disch := decide) only [m11,m10,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m9,state,arg,sp,xreg,areg]

theorem reserveRun (e : Boundary c p s) (h : Counting c p s t 14 0 (word (total c.q)) (buffered c p s)) :
    ∃ u, Segment c.base c.caller t (reserve c) u ∧ Staged c p s u := by
  let m14 := t
  obtain ⟨l14,state,arg,sp,xreg,areg,mem⟩ := h
  have ptr14 : m14.regs.get? .x11 = some (c.input) := arg
  have src14 : m14.regs.get? .x13 = some (word (total c.q)) := areg
  have ok14 : c.writable (c.input+8) := (.inr (.inl (.inr (.inl rfl))))
  let m15 := storeAdvanced p c.base 14 m14 (c.input+8) (word (total c.q))
  obtain ⟨h14,l15⟩ := l14.store (j:=15) (word:=word (total c.q)) (ptr:=c.input) (a:=c.input+8) e
    (.Regidx 13) (.Regidx 11) 8 rfl ok14 (alignWrite e ok14) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr14))
    (reg13 _ _ ((prepare_read (by decide)).trans src14)) rfl
  have r14 : Recorded c (event c.base 14 (some (c.input+8,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [ptr14]; rfl

  obtain ⟨call,st⟩ := transfer e l15
  have r15 : Recorded c (event c.base 15) m15 (enterLeaf c.base m15) := call.recorded rfl
  refine ⟨_,r14 (r15 (.done _)),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [savedEq]
    exact storeEq mem _ _ p
  · rw [enterLeaf,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkAddress _)
  all_goals simp (disch := decide) only [enter_other,m15,store_other,m14,sp,state,arg]

end Libp2p.GSRpc.RISCV64
