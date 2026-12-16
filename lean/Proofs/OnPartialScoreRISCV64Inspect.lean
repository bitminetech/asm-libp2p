import Proofs.OnPartialScoreRISCV64Lookup
noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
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



theorem inspect (e : Boundary c p s)
    (l23 : Live c p s t 23) (armed : Ready s t) (mem : t.mem = (located c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (inspectPath c) u ∧
      Live c p s u (if topic c.q = 18446744073709551615#64 then 36 else 26) ∧
      Ready s u ∧ u.mem = (located c p s).mem ∧ u.regs.get? .x2 = some c.frame := by
  let m23 := t
  have ptr23 : m23.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  have ok23 : c.readable (c.frame+48) 8  := ⟨rfl,.inl (ok48 c)⟩
  have read23 : loadWord p m23 (c.frame+48) = topic c.q := by
    rw [sameRead p mem]; exact latest e _ (ok48 c) _
  let m24 := advanceRegister c.base 23 m23 .x13 (topic c.q)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=c.frame) (a:=c.frame+48) (word:=topic c.q) e
    (.Regidx 2) (.Regidx 13) 48 .x13 id rfl ok23 (alignRead e ok23) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr23))
    read23 put13 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.frame+48,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr23]; rfl
  have ex24 := Observed.RISCV64.execute_addi (prepared c.base 24 m24) _ (.Regidx 0) (.Regidx 14) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 24 m24) = .ok 0#64 _ from rfl) (put14 _ _)
  let m25 := advanceRegister c.base 24 m24 .x14 (18446744073709551615#64)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x14 (18446744073709551615#64) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have bl : m25.regs.get? .x13 = some (topic c.q) := by
    simp (disch := decide) only [m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  have br : m25.regs.get? .x14 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]
  let m26 := go c.base 25 36 m25 (topic c.q = 18446744073709551615#64)
  obtain ⟨h25,l26⟩ := l25.choose (j:=36) (k:=26) e rfl (topic c.q = 18446744073709551615#64) (branch25 e l25 bl br)
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have a24 : Ready s m24 := armed.advance _ _ _ _ rfl
  have a25 : Ready s m25 := a24.advance _ _ _ _ rfl
  have a26 : Ready s m26 := a25.test _ _ _ _
  refine ⟨m26,r23 (r24 (r25 (.done _))),l26,a26,(go_mem _ _ _ _ _).trans mem,?_⟩
  · simp (disch := decide) only [m26,m25,m24,m23,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,BitVec.add_zero]

end Libp2p.OnPartialScore.RISCV64
