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


theorem stepFind (e : Boundary c p s)  (l12 : Live c p s t 12) (mem : t.mem = (saved c p s).mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k13 : t.regs.get? .x13 = some (c.q.tag)) :
    ∃ u, Segment c.base c.caller t (findPath c) u ∧ Stable p s u ∧ lookupArgs c p s u := by
  let m12 := t
  have ptr12 : m12.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have val12 : m12.regs.get? .x13 = some (c.q.tag) := by
    simp (disch := decide) only [m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  let m13 := storeAdvanced p c.base 12 m12 (c.frame+56) (c.q.tag)
  have ok12 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))
  obtain ⟨h12,l13⟩ := l12.store (j:=13) (word:=c.q.tag) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 13) (.Regidx 2) 56 rfl ok12 (alignWrite e ok12) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr12))
    (reg13 _ _ ((prepare_read (by decide)).trans val12)) rfl
  have r12 : Recorded c (event c.base 12 (some (c.frame+56,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr12]; rfl
  have src13 : m13.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have ex13 := Observed.RISCV64.execute_addi (prepared c.base 13 m13) _ (.Regidx 2) (.Regidx 11) 56 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src13)) (put11 _ _)
  let m14 := advanceRegister c.base 13 m13 .x11 (c.frame+56)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x11 (c.frame+56) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have src14 : m14.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  have ex14 := Observed.RISCV64.execute_addi (prepared c.base 14 m14) _ (.Regidx 2) (.Regidx 12) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src14)) (put12 _ _)
  let m15 := advanceRegister c.base 14 m14 .x12 (c.frame+48)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x12 (c.frame+48) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  let m16 := enterLookup c.base m15
  obtain ⟨h15,stable⟩ := transferLookup e l15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  refine ⟨m16,r12 (r13 (r14 (r15 (.done _)))),stable,⟨?_,?_,?_,?_,?_⟩,?_,(storeEq mem (c.frame+56) (c.q.tag) p)⟩
  · exact read_put _ _ _
  · unfold m16 enterLookup
    rw [read_put_other _ _ _ _ (by decide),read_put,linkLookup]
  · simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k13,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m16,m15,m14,m13,m12,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k13,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
