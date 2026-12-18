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


theorem stepKind (e : Boundary c p s) (value : loadWord p m (c.frame+40) = c.q.wire) (l35 : Live c p s t 35) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state)) :
    ∃ u, Segment c.base c.caller t (kindPath c) u ∧ Live c p s u (if c.q.wire ≠ 0#64 then 73 else 37) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x14 = some (c.q.wire) := by
  let m35 := t
  have ptr35 : m35.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  have ok35 : c.readable (c.frame+40) 8 := ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩
  have read35 : loadWord p m35 (c.frame+40) = c.q.wire := by
    rw [sameRead p (show m35.mem = (m).mem from mem)]
    exact value
  let m36 := advanceRegister c.base 35 m35 .x14 (c.q.wire)
  obtain ⟨h35,l36⟩ := l35.load (j:=36) (ptr:=c.frame) (a:=c.frame+40) (word:=c.q.wire) e
    (.Regidx 2) (.Regidx 14) 40 .x14 id rfl ok35 (alignRead e ok35) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr35))
    read35 put14 rfl (by decide) rfl
  have r35 : Recorded c (event c.base 35 (some (c.frame+40,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr35]; rfl
  have bl : m36.regs.get? .x14 = some (c.q.wire) := by
    simp (disch := decide) only [m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  let m37 := go c.base 36 73 m36 (c.q.wire ≠ 0#64)
  obtain ⟨h36,l37⟩ := l36.choose (j:=73) (k:=37) e rfl (c.q.wire ≠ 0#64) (branch36 e l36 bl)
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  refine ⟨m37,r35 (r36 (.done _)),l37,(go_mem _ 36 73 m36 (c.q.wire ≠ 0#64)).trans mem,?_,?_,?_⟩
  · simp (disch := decide) only [m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m37,m36,m35,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
