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


theorem stepUnwanted (e : Boundary c p s) (value : loadWord p m (c.frame+40) = c.q.wire) (l65 : Live c p s t 65) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (unwantedPath c) u ∧ Live c p s u (if c.q.wire = 0#64 then 76 else 67) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x14 = some (c.q.wire) := by
  let m65 := t
  have ptr65 : m65.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m65,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have ok65 : c.readable (c.frame+40) 8 := ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩
  have read65 : loadWord p m65 (c.frame+40) = c.q.wire := by
    rw [sameRead p (show m65.mem = (m).mem from mem)]
    exact value
  let m66 := advanceRegister c.base 65 m65 .x14 (c.q.wire)
  obtain ⟨h65,l66⟩ := l65.load (j:=66) (ptr:=c.frame) (a:=c.frame+40) (word:=c.q.wire) e
    (.Regidx 2) (.Regidx 14) 40 .x14 id rfl ok65 (alignRead e ok65) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr65))
    read65 put14 rfl (by decide) rfl
  have r65 : Recorded c (event c.base 65 (some (c.frame+40,8))) m65 m66 := by
    apply h65.recorded
    change event c.base 65 ((m65.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr65]; rfl
  have bl : m66.regs.get? .x14 = some (c.q.wire) := by
    simp (disch := decide) only [m66,m65,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  let m67 := go c.base 66 76 m66 (c.q.wire = 0#64)
  obtain ⟨h66,l67⟩ := l66.choose (j:=76) (k:=67) e rfl (c.q.wire = 0#64) (branch66 e l66 bl)
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  refine ⟨m67,r65 (r66 (.done _)),l67,(go_mem _ 66 76 m66 (c.q.wire = 0#64)).trans mem,?_,?_⟩
  · simp (disch := decide) only [m67,m66,m65,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m67,m66,m65,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
