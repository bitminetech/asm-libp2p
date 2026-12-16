import Proofs.GSSendSubRISCV64Lengths
noncomputable section
namespace Libp2p.GSSendSub.RISCV64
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



theorem saveBodyRun (e : Boundary c p s) (h : Counting c p s t 11 0 (topicSize c.q) (spills c p s)) :
    ∃ u, Segment c.base c.caller t (saveBody c) u ∧
      Counting c p s u 19 (inner c.q) (bodySize c.q+1) (buffered c p s) := by
  let m11 := t
  obtain ⟨l11,state,arg,sp,xreg,areg,mem⟩ := h
  have rd11 : loadWord p m11 (c.input+64) = flag (wants c.q) := by
    rw [sameRead p (show m11.mem = (spills c p s).mem from mem)]; exact initialWantsbit e
  have p11 : m11.regs.get? .x11 = some (c.input) := arg
  have ok11 : c.readable (c.input+64) 8 := ⟨rfl,(.inr (.inr (.inr (.inl rfl))))⟩
  let m12 := advanceRegister c.base 11 m11 .x12 (flag (wants c.q))
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.input) (a:=c.input+64) (word:=flag (wants c.q)) e
    (.Regidx 11) (.Regidx 12) 64 .x12 id rfl ok11 (alignRead e ok11) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p11)) rd11 put12 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.input+64,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x11).map (fun x => (x + (64#64),8))) = _
    rw [p11]; rfl
  have v12 : m12.regs.get? .x13 = some (topicSize c.q) := by
    simp (disch := decide) only [m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11,areg]
  have d12 : m12.regs.get? .x12 = some (flag (wants c.q)) := by
    simp (disch := decide) only [m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11]
  have add12 := Observed.RISCV64.execute_add (prepared c.base 12 m12) _
    (.Regidx 12) (.Regidx 13) (.Regidx 13) (topicSize c.q) (flag (wants c.q))
    (reg13 _ _ ((prepare_read (by decide)).trans v12))
    (reg12 _ _ ((prepare_read (by decide)).trans d12)) (put13 _ _)
  let m13 := advanceRegister c.base 12 m12 .x13 (topicSize c.q+flag (wants c.q))
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x13 (topicSize c.q+flag (wants c.q)) rfl (by decide) rfl add12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have v13 : m13.regs.get? .x13 = some (topicSize c.q+flag (wants c.q)) := by
    simp (disch := decide) only [m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11,areg]
  have d13 : m13.regs.get? .x12 = some (flag (wants c.q)) := by
    simp (disch := decide) only [m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11]
  have add13 := Observed.RISCV64.execute_add (prepared c.base 13 m13) _
    (.Regidx 12) (.Regidx 13) (.Regidx 13) (topicSize c.q+flag (wants c.q)) (flag (wants c.q))
    (reg13 _ _ ((prepare_read (by decide)).trans v13))
    (reg12 _ _ ((prepare_read (by decide)).trans d13)) (put13 _ _)
  let m14 := advanceRegister c.base 13 m13 .x13 (topicSize c.q+flag (wants c.q)+flag (wants c.q))
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x13 (topicSize c.q+flag (wants c.q)+flag (wants c.q)) rfl (by decide) rfl add13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have rd14 : loadWord p m14 (c.input+72) = flag (sends c.q) := by
    rw [sameRead p (show m14.mem = (spills c p s).mem from mem)]; exact initialSendsbit e
  have p14 : m14.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m14,m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11,arg]
  have ok14 : c.readable (c.input+72) 8 := ⟨rfl,(.inr (.inr (.inr (.inr rfl))))⟩
  let m15 := advanceRegister c.base 14 m14 .x12 (flag (sends c.q))
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.input) (a:=c.input+72) (word:=flag (sends c.q)) e
    (.Regidx 11) (.Regidx 12) 72 .x12 id rfl ok14 (alignRead e ok14) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p14)) rd14 put12 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.input+72,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x11).map (fun x => (x + (72#64),8))) = _
    rw [p14]; rfl
  have v15 : m15.regs.get? .x13 = some (topicSize c.q+flag (wants c.q)+flag (wants c.q)) := by
    simp (disch := decide) only [m15,m14,m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11,areg]
  have d15 : m15.regs.get? .x12 = some (flag (sends c.q)) := by
    simp (disch := decide) only [m15,m14,m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11]
  have add15 := Observed.RISCV64.execute_add (prepared c.base 15 m15) _
    (.Regidx 12) (.Regidx 13) (.Regidx 13) (topicSize c.q+flag (wants c.q)+flag (wants c.q)) (flag (sends c.q))
    (reg13 _ _ ((prepare_read (by decide)).trans v15))
    (reg12 _ _ ((prepare_read (by decide)).trans d15)) (put13 _ _)
  let m16 := advanceRegister c.base 15 m15 .x13 (topicSize c.q+flag (wants c.q)+flag (wants c.q)+flag (sends c.q))
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x13 (topicSize c.q+flag (wants c.q)+flag (wants c.q)+flag (sends c.q)) rfl (by decide) rfl add15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have v16 : m16.regs.get? .x13 = some (topicSize c.q+flag (wants c.q)+flag (wants c.q)+flag (sends c.q)) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11,areg]
  have d16 : m16.regs.get? .x12 = some (flag (sends c.q)) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11]
  have add16 := Observed.RISCV64.execute_add (prepared c.base 16 m16) _
    (.Regidx 12) (.Regidx 13) (.Regidx 13) (topicSize c.q+flag (wants c.q)+flag (wants c.q)+flag (sends c.q)) (flag (sends c.q))
    (reg13 _ _ ((prepare_read (by decide)).trans v16))
    (reg12 _ _ ((prepare_read (by decide)).trans d16)) (put13 _ _)
  let m17 := advanceRegister c.base 16 m16 .x13 (topicSize c.q+flag (wants c.q)+flag (wants c.q)+flag (sends c.q)+flag (sends c.q))
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x13 (topicSize c.q+flag (wants c.q)+flag (wants c.q)+flag (sends c.q)+flag (sends c.q)) rfl (by decide) rfl add16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have rd17 : loadWord p m17 (c.input+56) = inner c.q := by
    rw [sameRead p (show m17.mem = (spills c p s).mem from mem)]; exact initialSubscribe e
  have p17 : m17.regs.get? .x11 = some (c.input) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11,arg]
  have ok17 : c.readable (c.input+56) 8 := ⟨rfl,(.inl (w56 c))⟩
  let m18 := advanceRegister c.base 17 m17 .x12 (inner c.q)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.input) (a:=c.input+56) (word:=inner c.q) e
    (.Regidx 11) (.Regidx 12) 56 .x12 id rfl ok17 (alignRead e ok17) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p17)) rd17 put12 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.input+56,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map (fun x => (x + (56#64),8))) = _
    rw [p17]; rfl
  have v18 : m18.regs.get? .x13 = some (topicSize c.q+flag (wants c.q)+flag (wants c.q)+flag (sends c.q)+flag (sends c.q)) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11,areg]
  have add18 := Observed.RISCV64.execute_addi (prepared c.base 18 m18) _
    (.Regidx 13) (.Regidx 13) (1) (topicSize c.q+flag (wants c.q)+flag (wants c.q)+flag (sends c.q)+flag (sends c.q)) (reg13 _ _ ((prepare_read (by decide)).trans v18)) (put13 _ _)
  let m19 := advanceRegister c.base 18 m18 .x13 (topicSize c.q+flag (wants c.q)+flag (wants c.q)+flag (sends c.q)+flag (sends c.q)+1)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x13 (topicSize c.q+flag (wants c.q)+flag (wants c.q)+flag (sends c.q)+flag (sends c.q)+1) rfl (by decide) rfl add18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  refine ⟨m19,r11 ( r12 ( r13 ( r14 ( r15 ( r16 ( r17 ( r18 ( .done _)))))))),⟨l19,?_, ?_, ?_, ?_, ?_, mem⟩⟩
  all_goals simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m11,state,sp,arg,bodySize]

theorem reserveRun (e : Boundary c p s) (h : Counting c p s t 22 0 (rpc c.q).length (buffered c p s)) :
    ∃ u, Segment c.base c.caller t (reservePhase c) u ∧ ReserveArgs c p s u := by
  let m22 := t
  obtain ⟨l22,state,arg,sp,xreg,areg,mem⟩ := h
  have ptr22 : m22.regs.get? .x11 = some c.input := arg
  have src22 : m22.regs.get? .x13 = some ((rpc c.q).length) := areg
  have ok22 : c.writable (c.input+16) := w16 c
  let m23 := storeAdvanced p c.base 22 m22 (c.input+16) ((rpc c.q).length)
  obtain ⟨h22,l23⟩ := l22.store (j:=23) (word:=(rpc c.q).length) (ptr:=c.input) (a:=c.input+16) e
    (.Regidx 13) (.Regidx 11) 16 rfl ok22 (alignWrite e ok22) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr22))
    (reg13 _ _ ((prepare_read (by decide)).trans src22)) rfl
  have r22 : Recorded c (event c.base 22 (some (c.input+16,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map (fun x => (x + (16#64),8))) = _
    rw [ptr22]; rfl
  have add23 := Observed.RISCV64.execute_addi (prepared c.base 23 m23) _
    (.Regidx 0) (.Regidx 12) (1) (0) rfl (put12 _ _)
  let m24 := advanceRegister c.base 23 m23 .x12 (1)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x12 (1) rfl (by decide) rfl add23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have ptr24 : m24.regs.get? .x11 = some c.input := by
    simp (disch := decide) only [m24,m23,stored_other,go_other,proceeded,redirected,advance_other,store_other,advance_known,m22,arg]
  have src24 : m24.regs.get? .x12 = some (1) := advance_known _ _ _ _ _ (by decide)
  have ok24 : c.writable (c.input+24) := w24 c
  let m25 := storeAdvanced p c.base 24 m24 (c.input+24) (1)
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (word:=1) (ptr:=c.input) (a:=c.input+24) e
    (.Regidx 12) (.Regidx 11) 24 rfl ok24 (alignWrite e ok24) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr24))
    (reg12 _ _ ((prepare_read (by decide)).trans src24)) rfl
  have r24 : Recorded c (event c.base 24 (some (c.input+24,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x11).map (fun x => (x + (24#64),8))) = _
    rw [ptr24]; rfl
  obtain ⟨call,st⟩ := transferReserve e l25
  have r25 : Recorded c (event c.base 25) m25 (enterReserve c.base m25) := call.recorded rfl
  refine ⟨_,r22 ( r23 ( r24 ( r25 ( .done _)))),st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · rw [savedEq,sized]
    exact storeEq (storeEq mem (c.input+16) (rpc c.q).length p) (c.input+24) 1 p
  · rw [enterReserve,read_put_other _ _ _ _ (by decide),read_put]
    exact congrArg some (linkReserve _)
  all_goals simp (disch := decide) only [enterReserve_other,m25,m24,m23,m22,advance_other,store_other,sp,state,arg]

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


end Libp2p.GSSendSub.RISCV64
