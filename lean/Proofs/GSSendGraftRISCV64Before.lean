import Proofs.GSSendGraftRISCV64Lengths
noncomputable section
namespace Libp2p.GSSendGraft.RISCV64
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



theorem saveBodyRun (e : Boundary c p s) (h : Counting c p s t 11 0 (inner c.q) (spills c p s)) :
    ∃ u, Segment c.base c.caller t (saveBody c) u ∧
      Counting c p s u 14 (inner c.q) (inner c.q+1) (buffered c p s) := by
  let m11 := t
  obtain ⟨l11,state,arg,sp,xreg,areg,mem⟩ := h
  have ptr11 : m11.regs.get? .x11 = some c.input := arg
  have src11 : m11.regs.get? .x13 = some (inner c.q) := areg
  have ok11 : c.writable (c.input+56) := w56 c
  let m12 := storeAdvanced p c.base 11 m11 (c.input+56) (inner c.q)
  obtain ⟨h11,l12⟩ := l11.store (j:=12) (word:=inner c.q) (ptr:=c.input) (a:=c.input+56) e
    (.Regidx 13) (.Regidx 11) 56 rfl ok11 (alignWrite e ok11) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr11))
    (reg13 _ _ ((prepare_read (by decide)).trans src11)) rfl
  have r11 : Recorded c (event c.base 11 (some (c.input+56,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [ptr11]; rfl
  have v12 : m12.regs.get? .x13 = some (inner c.q) := by
    simp (disch := decide) only [m12,go_other,proceeded,redirected,stored_other,advance_other,store_other,advance_known,m11,state,arg,sp,xreg,areg]
  have add12 := Observed.RISCV64.execute_addi (prepared c.base 12 m12) _
    (.Regidx 13) (.Regidx 12) (0) (inner c.q) (reg13 _ _ ((prepare_read (by decide)).trans v12)) (put12 _ _)
  rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl,BitVec.add_zero] at add12
  let m13 := advanceRegister c.base 12 m12 .x12 (inner c.q)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x12 (inner c.q) rfl (by decide) rfl add12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have v13 : m13.regs.get? .x13 = some (inner c.q) := by
    simp (disch := decide) only [m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11,areg]
  have add13 := Observed.RISCV64.execute_addi (prepared c.base 13 m13) _
    (.Regidx 13) (.Regidx 13) (1) (inner c.q) (reg13 _ _ ((prepare_read (by decide)).trans v13)) (put13 _ _)
  let m14 := advanceRegister c.base 13 m13 .x13 (inner c.q+1)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x13 (inner c.q+1) rfl (by decide) rfl add13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  refine ⟨m14,r11 ( r12 ( r13 ( .done _))),⟨l14,?_, ?_, ?_, ?_, ?_, storeEq mem (c.input+56) (inner c.q) p⟩⟩
  all_goals simp (disch := decide) only [m14,m13,m12,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11,state,arg,sp]

theorem reserveRun (e : Boundary c p s) (h : Counting c p s t 17 0 (rpc c.q).length (buffered c p s)) :
    ∃ u, Segment c.base c.caller t (reservePhase c) u ∧ ReserveArgs c p s u := by
  let m17 := t
  obtain ⟨l17,state,arg,sp,xreg,areg,mem⟩ := h
  have ptr17 : m17.regs.get? .x11 = some c.input := arg
  have src17 : m17.regs.get? .x13 = some ((rpc c.q).length) := areg
  have ok17 : c.writable (c.input+16) := w16 c
  let m18 := storeAdvanced p c.base 17 m17 (c.input+16) ((rpc c.q).length)
  obtain ⟨h17,l18⟩ := l17.store (j:=18) (word:=(rpc c.q).length) (ptr:=c.input) (a:=c.input+16) e
    (.Regidx 13) (.Regidx 11) 16 rfl ok17 (alignWrite e ok17) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr17))
    (reg13 _ _ ((prepare_read (by decide)).trans src17)) rfl
  have r17 : Recorded c (event c.base 17 (some (c.input+16,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun x => (x + (16#64),8))) = _
    rw [ptr17]; rfl
  have add18 := Observed.RISCV64.execute_addi (prepared c.base 18 m18) _
    (.Regidx 0) (.Regidx 12) (3) (0) rfl (put12 _ _)
  let m19 := advanceRegister c.base 18 m18 .x12 (3)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x12 (3) rfl (by decide) rfl add18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have ptr19 : m19.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m19,m18,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m17,arg]
  have src19 : m19.regs.get? .x12 = some (3) := advance_known _ _ _ _ _ (by decide)
  have ok19 : c.writable (c.input+24) := w24 c
  let m20 := storeAdvanced p c.base 19 m19 (c.input+24) (3)
  obtain ⟨h19,l20⟩ := l19.store (j:=20) (word:=3) (ptr:=c.input) (a:=c.input+24) e
    (.Regidx 12) (.Regidx 11) 24 rfl ok19 (alignWrite e ok19) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr19))
    (reg12 _ _ ((prepare_read (by decide)).trans src19)) rfl
  have r19 : Recorded c (event c.base 19 (some (c.input+24,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x11).map (fun x => (x + (24#64),8))) = _
    rw [ptr19]; rfl
  obtain ⟨call,st⟩ := transferReserve e l20
  have r20 : Recorded c (event c.base 20) m20 (enterReserve c.base m20) := call.recorded rfl
  refine ⟨_,r17 ( r18 ( r19 ( r20 ( .done _)))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [savedEq,sized]
    exact storeEq (storeEq mem (c.input+16) (rpc c.q).length p) (c.input+24) 3 p
  · rw [enterReserve,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkReserve _)
  all_goals simp (disch := decide) only [enterReserve_other,m20,m19,m18,m17,advance_other,store_other,sp,state,arg]

theorem beforeRun (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (before c) u ∧ ReserveArgs c p s u := by
  obtain ⟨_,p0,h0⟩ := beginHeader e
  obtain ⟨_,p1,h1⟩ := innerLoop e (GSRpc.encoding (count c.q)) h0
  rw [innerEq c.q] at h1
  obtain ⟨_,p2,h2⟩ := saveBodyRun e h1
  obtain ⟨_,p3,h3⟩ := outerLoop e (GSRpc.encoding (inner c.q)) h2
  rw [outerEq c.q] at h3
  obtain ⟨u,p4,h4⟩ := reserveRun e h3
  exact ⟨u,(((p0.append p1).append p2).append p3).append p4,h4⟩


end Libp2p.GSSendGraft.RISCV64
