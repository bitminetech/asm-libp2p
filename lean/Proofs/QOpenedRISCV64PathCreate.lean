import Proofs.QOpenedRISCV64Ranges
noncomputable section
namespace Libp2p.QOpened.RISCV64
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

open SeenFind (AtByte)

variable {m n h : Machine}


theorem stepCreate (e : Boundary c p s)  (l56 : Live c p s t 56) (mem : t.mem = h.mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k14 : t.regs.get? .x14 = some (c.q.wire)) :
    ∃ u, Segment c.base c.caller t (createPath c) u ∧ Stable p s u ∧ createArgs c p h u := by
  let m56 := t
  have ptr56 : m56.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m56,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have val56 : m56.regs.get? .x14 = some (c.q.wire) := by
    simp (disch := decide) only [m56,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  let m57 := storeAdvanced p c.base 56 m56 (c.frame+80) (c.q.wire)
  have ok56 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))
  obtain ⟨h56,l57⟩ := l56.store (j:=57) (word:=c.q.wire) (ptr:=c.frame) (a:=c.frame+80) e
    (.Regidx 14) (.Regidx 2) 80 rfl ok56 (alignWrite e ok56) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr56))
    (reg14 _ _ ((prepare_read (by decide)).trans val56)) rfl
  have r56 : Recorded c (event c.base 56 (some (c.frame+80,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr56]; rfl
  have ex57 := Observed.RISCV64.execute_addi (prepared c.base 57 m57) _ (.Regidx 0) (.Regidx 13) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 57 m57) = .ok 0#64 _ from rfl) (put13 _ _)
  let m58 := advanceRegister c.base 57 m57 .x13 (0#64)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x13 (0#64) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have ptr58 : m58.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m58,m57,m56,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have val58 : m58.regs.get? .x13 = some (0#64) := by
    simp (disch := decide) only [m58,m57,m56,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  let m59 := storeAdvanced p c.base 58 m58 (c.frame+88) (0#64)
  have ok58 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,rfl⟩ : c.writable (c.frame+88))
  obtain ⟨h58,l59⟩ := l58.store (j:=59) (word:=0#64) (ptr:=c.frame) (a:=c.frame+88) e
    (.Regidx 13) (.Regidx 2) 88 rfl ok58 (alignWrite e ok58) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr58))
    (reg13 _ _ ((prepare_read (by decide)).trans val58)) rfl
  have r58 : Recorded c (event c.base 58 (some (c.frame+88,8))) m58 m59 := by
    apply h58.recorded
    change event c.base 58 ((m58.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr58]; rfl
  have src59 : m59.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m59,m58,m57,m56,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ex59 := Observed.RISCV64.execute_addi (prepared c.base 59 m59) _ (.Regidx 2) (.Regidx 11) 72 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src59)) (put11 _ _)
  let m60 := advanceRegister c.base 59 m59 .x11 (c.frame+72)
  obtain ⟨h59,l60⟩ := l59.writeReg (j:=60) e .x11 (c.frame+72) rfl (by decide) rfl ex59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  have src60 : m60.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m60,m59,m58,m57,m56,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  have ex60 := Observed.RISCV64.execute_addi (prepared c.base 60 m60) _ (.Regidx 2) (.Regidx 12) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src60)) (put12 _ _)
  let m61 := advanceRegister c.base 60 m60 .x12 (c.frame+48)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x12 (c.frame+48) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  let m62 := enterCreate c.base m61
  obtain ⟨h61,stable⟩ := transferCreate e l61
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  refine ⟨m62,r56 (r57 (r58 (r59 (r60 (r61 (.done _)))))),stable,⟨?_,?_,?_,?_,?_⟩,?_,(storeEq (storeEq mem (c.frame+80) (c.q.wire) p) (c.frame+88) (0#64) p)⟩
  · exact read_put _ _ _
  · unfold m62 enterCreate
    rw [read_put_other _ _ _ _ (by decide),read_put,linkCreate]
  · simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k14,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
