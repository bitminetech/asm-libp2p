import Proofs.YamuxStreamRISCV64Restore
import Proofs.YamuxStreamRISCV64Rows
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


theorem stepResumeOther (e : Boundary c p s) {w : Machine} (l25 : Live c p s t 25)
    (mem : t.mem = w.mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (resumeOtherPath c) u ∧ Live c p s u 62 ∧ u.mem = w.mem ∧
      u.regs.get? .x2 = some (c.frame) := by
  let m25 := t
  let m26 := redirect c.base 25 62 m25
  obtain ⟨h25,l26⟩ := jump25 e l25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  exact ⟨m26,r25 (.done _),l26,mem,by simp (disch := decide) only [m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]⟩

theorem stepResumeReset (e : Boundary c p s) {w : Machine} (l59 : Live c p s t 59)
    (mem : t.mem = w.mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (resumeResetPath c) u ∧ Live c p s u 62 ∧ u.mem = w.mem ∧
      u.regs.get? .x2 = some (c.frame) := by
  let m59 := t
  let m60 := redirect c.base 59 62 m59
  obtain ⟨h59,l60⟩ := jump59 e l59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  exact ⟨m60,r59 (.done _),l60,mem,by simp (disch := decide) only [m60,m59,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]⟩

theorem stepReject (e : Boundary c p s) (l60 : Live c p s t 60)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (out : t.regs.get? .x12 = some (c.actions)) :
    ∃ u, Segment c.base c.caller t (rejectPath c) u ∧ Live c p s u 62 ∧
      u.mem = (storeWord p (found c p s) c.actions (-1)).mem ∧ u.regs.get? .x2 = some c.frame := by
  let m60 := t
  have ex60 := Observed.RISCV64.execute_addi (prepared c.base 60 m60) _ (.Regidx 0) (.Regidx 14) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 60 m60) = .ok 0#64 _ from rfl) (put14 _ _)
  let m61 := advanceRegister c.base 60 m60 .x14 (-1#64)
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x14 (-1#64) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have ptr61 : m61.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m61,m60,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  have val61 : m61.regs.get? .x14 = some (-1#64) := by
    simp (disch := decide) only [m61,m60,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  let m62 := storeAdvanced p c.base 61 m61 (c.actions) (-1#64)
  obtain ⟨h61,l62⟩ := l61.store (j:=62) (word:=-1#64) (ptr:=c.actions) (a:=c.actions) e
    (.Regidx 14) (.Regidx 12) 0 rfl (outputW c) (alignWrite e (outputW c)) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr61))
    (reg14 _ _ ((prepare_read (by decide)).trans val61)) rfl
  have r61 : Recorded c (event c.base 61 (some (c.actions,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr61]; simp
  exact ⟨m62,r60 (r61 (.done _)),l62,storeEq mem _ _ p,by simp (disch := decide) only [m62,m61,m60,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]⟩

end Libp2p.YamuxStream.RISCV64
